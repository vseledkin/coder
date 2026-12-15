"""Fetch public catalog evidence and emit only unsigned integers for Lean."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from decimal import Decimal
from hashlib import sha256
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import subprocess
import sys

directory = Path(sys.argv[1]) / "catalog"
directory.mkdir()
profiles = json.loads(Path("src/catalog/openai.json").read_text())
legacy = json.loads(Path("src/models.json").read_text())


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


class Visible(HTMLParser):
    def __init__(self):
        super().__init__()
        self.parts = []
        self.skip = False

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style"):
            self.skip = True

    def handle_endtag(self, tag):
        if tag in ("script", "style"):
            self.skip = False

    def handle_data(self, text):
        if not self.skip:
            self.parts.append(text)


def fetch(pair):
    name, url = pair
    path = directory / name
    subprocess.run(["curl", "-q", "--fail", "--silent", "--show-error", "--retry", "2",
                    "--max-time", "35", "--max-filesize", "67108864", "--proto", "=https",
                    "--output", str(path), url], check=True)
    data = path.read_bytes()
    return {"file": name, "url": url, "observed_at": utc(), "sha256": sha256(data).hexdigest()}


def visible(name):
    parser = Visible()
    parser.feed((directory / name).read_text())
    return " ".join(" ".join(parser.parts).split())


def match(pattern, text):
    found = re.search(pattern, text)
    if not found:
        raise ValueError("Missing or changed evidence for " + pattern)
    return found.groups()


def number(s):
    return int(s.replace(",", ""))


def money(value):
    n = Decimal(value) * 1000
    if not n.is_finite() or n < 0 or n != int(n):
        raise ValueError("Rate outside exact milli-USD precision")
    return int(n)


def api_row(model, codex):
    page = visible(model + ".html")
    if not re.fullmatch(r"gpt-[\d.]+-[a-z]+", model) or model not in page:
        raise ValueError("Missing model identity")
    window, inp, out = match(r"([\d,]+) context window (?:([\d,]+) max input tokens )?([\d,]+) max output tokens", page)
    plain, read, write, output = match(
        r"Text tokens Per 1M tokens Input \$([\d.]+) Cached input \$([\d.]+) (?:Cache writes \$([\d.]+) )?Output \$([\d.]+)", page)
    if not write:
        match(r"Cache writes are billed at 1\.25x the uncached input token rate", page)
    base = [money(plain), money(read), money(write or Decimal(plain) * Decimal("1.25")), money(output)]
    if "Above 272,000 input tokens" in page:
        high, cached, output, writes = match(
            r"Above 272,000 input tokens, long-context rates apply to the entire request\. Standard input costs \$([\d.]+), cached input costs \$([\d.]+), and output costs \$([\d.]+) per million tokens\. Cache writes cost \$([\d.]+) for 30 minutes", page)
        long = list(map(money, [high, cached, writes, output]))
    else:
        match(r"(?:more than |>)272K input tokens(?: are priced at 2x input(?: and cache rates)? and 1\.5x output|, input and cache rates double and output costs 1\.5 times the short-context rate) for the full request", page)
        long = [x * 2 for x in base[:3]] + [money(Decimal(output) * Decimal('1.5'))]
    default, maximum = 0, 0
    if model in ("gpt-6.3-astra", "gpt-6.2-sol"):
        default = number(match(r"codex -m " + re.escape(model) + r" .{0,160}?Default context in Codex ([\d,]+) tokens", codex)[0])
        maximum = number(match(r"GPT-6\.3 Astra or GPT-6\.2 Sol in Codex.{0,150}?supports up to ([\d,]+) tokens for either model", codex)[0])
    return [number(window), number(inp or "0"), number(out), default, maximum, 272000] + base + long


def dev_row(model, dev):
    data = dev["openai"]["models"][model]
    cost = data["cost"]
    tier, = [v for v in cost["tiers"] if v["tier"]["type"] == "context"]
    prices = [money(row[key]) for row in (cost, tier) for key in ("input", "cache_read", "cache_write", "output")]
    limits = data["limit"]
    return [limits["context"], limits["input"], limits["output"], tier["tier"]["size"]] + prices


def equation(name, expression, rows):
    # Remote strings never become Lean syntax, including inside comments.
    if not rows or not all(type(n) is int and 0 <= n < 2**53 for row in rows for n in row):
        raise ValueError("Invalid numeric evidence")
    return f"theorem {name} : {expression} = {json.dumps(rows)} := by decide +kernel\n"


def run():
    sources = [("models.dev.json", "https://models.dev/api.json"),
               ("codex.html", "https://learn.chatgpt.com/docs/models")]
    for model in profiles:
        if not re.fullmatch(r"gpt-[\d.]+-[a-z]+", model):
            raise ValueError("Invalid OpenAI model ID")
        sources.append((model + ".html", "https://developers.openai.com/api/docs/models/" + model))
    with ThreadPoolExecutor(max_workers=4) as pool:
        manifest = list(pool.map(fetch, sources))
    (directory / "sources.json").write_text(json.dumps(manifest, indent=2))
    dev = json.loads((directory / "models.dev.json").read_bytes(), parse_float=Decimal)
    codex = visible("codex.html")
    api, secondary = [], []
    for model in profiles:
        try:
            key = list(model.encode()) + [0]
            api.append(key + api_row(model, codex))
            secondary.append(key + dev_row(model, dev))
        except Exception as exc:
            raise ValueError(f"{model}: {exc}") from exc
    audit = {name: [provider for provider, data in dev.items() if name in data.get("models", {})]
             for name in legacy}
    (directory / "coverage.json").write_text(json.dumps(audit, indent=2))
    print(f"models.dev has exact ID matches for {sum(map(bool,audit.values()))}/{len(audit)} offline entries. IDs alone do not confirm prices.", flush=True)
    proof = "import Coder.Catalog\nopen Coder.Catalog\nset_option maxHeartbeats 4000000\n"
    proof += equation("officialPages", "openai.map documentRow", api)
    proof += equation("modelsDev", "openai.map devRow", secondary)
    if os.environ.get("CODER_VERIFY_CODEX") == "1":
        raw = subprocess.check_output([sys.argv[2], "--auth", "codex", "models", "--metadata"], timeout=90)
        offers = json.loads(raw)
        facts = []
        for row in offers:
            default, maximum = row["context_window"], row.get("max_context_window", row["context_window"])
            if not 0 < default <= maximum <= 100000000:
                raise ValueError("Inconsistent Codex context limits")
            facts.append([row["id"], default, maximum])
        (directory / "codex-observed.json").write_text(json.dumps({"observed_at":utc(),"windows":facts}, indent=2))
        pairs = [list(name.encode()) + [0,d,m] for name,d,m in facts if name in profiles and "codex" in profiles[name]]
        if not pairs:
            raise ValueError("No known Codex profile was visible to verify")
        proof += f"theorem codexOffers : ({json.dumps(pairs)} : List (List Nat)).all (fun row => (openai.map codexRow).contains row) = true := by decide +kernel\n"
        print(f"Codex listed {len(facts)} models. Checking {len(pairs)} documented profiles.", flush=True)
    (directory / "External.lean").write_text(proof)
    subprocess.run(["lake","env","lean","-s65536","-DwarningAsError=true",str(directory/"External.lean")],
                   cwd="verification", check=True)
    print(f"Lean matched {len(api)} OpenAI API profiles against official pages and models.dev. Evidence in {directory}")


if __name__ == "__main__":
    run()
