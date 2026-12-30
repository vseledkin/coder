"""Observe Make's package selection without running Cargo or modifying the install root."""
import json
import subprocess


def counts(*goals):
    plan = subprocess.check_output(
        ["make", "-n", "CARGO=cargo", *goals], cwd="..", text=True
    )
    paths = [line.split()[3] for line in plan.splitlines()
             if line.strip().startswith("cargo install --path ")]
    packages = (".", "voice", "crates/coder-scope")
    if set(paths).difference(packages):
        raise ValueError(f"Unexpected install paths: {paths}")
    return [paths.count(package) for package in packages]


goals = ("install", "install-voice", "install-scope")
print(json.dumps([counts(goal) for goal in goals] + [counts(*goals)], separators=(",", ":")))
