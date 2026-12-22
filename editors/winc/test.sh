#!/bin/sh
# Test the Winc plugin offline. Usage: editors/winc/test.sh CODER
# CODER must have the program command, for example the binary from make build.
set -eu
coder=${1:?usage: editors/winc/test.sh CODER}
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
check=$here/sigil/scripts/check.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }

# The grammar and the parser must reserve the same words.
sed -n '/^const KEYWORDS/,/^];/s/^ *"\([a-z]*\)",$/\1/p' "$root/crates/sigil-lang/src/parse.rs" | sort >"$tmp/parser"
sed -n '/^keywords/,/^$/p' "$here/sigil/languages/sigil.syntax" | grep '^  ' | tr -s ' ' '\n' | sed '/^$/d' | sort >"$tmp/grammar"
[ -s "$tmp/parser" ] || fail 'no keywords found in parse.rs'
diff "$tmp/parser" "$tmp/grammar" || fail 'keywords differ from parse.rs'

# expect FILE STATUS OUTPUT, where OUTPUT omits the file name.
expect() {
    status=0
    out=$("$check" "$1" "$coder" 2>&1) || status=$?
    [ "$status" -eq "$2" ] || fail "$1: exit $status, expected $2: $out"
    [ "$out" = "$3" ] || fail "$1: $out"
}
b=$root/benchmarks/sigil
expect "$b/coder.sgl" 0 'Sigil 0: 2 agent(s) checked'
expect "$b/echo.sgl" 0 'Sigil 0: 1 agent(s) checked'
expect "$b/invalid/gap.sgl" 2 "$b/invalid/gap.sgl:7:5-9: error: uncovered guard value (witness 2) [SG202]"
expect "$b/invalid/recursive.sgl" 2 "$b/invalid/recursive.sgl:2:7-16: error: recursive agent definition [SG204]"
for f in "$b"/invalid/*.sgl; do
    "$check" "$f" "$coder" >"$tmp/out" 2>&1 && fail "$f was accepted"
    grep -Eq ':[0-9]+:[0-9]+-[0-9]+: error: .* \[SG[0-9]+\]$' "$tmp/out" || fail "$f: $(cat "$tmp/out")"
done

# Errors on line 1, and byte columns after text that is not ASCII.
printf 'agent' >"$tmp/first line.sgl"
expect "$tmp/first line.sgl" 2 "$tmp/first line.sgl:1:1-6: error: unexpected token or incomplete declaration [SG001]"
printf 'sigil 0\nagent A {\n output y : Text\n node n : Identity { value = "\303\251" ; }\n' >"$tmp/utf8.sgl"
expect "$tmp/utf8.sgl" 2 "$tmp/utf8.sgl:4:35-36: error: unexpected source character [SG001]"

# A release without the program command must never receive a prompt.
cat >"$tmp/coder" <<'EOF'
#!/bin/sh
case "$*" in *--help*) echo 'Usage: coder [OPTIONS] [FIRST]...' ;; *) : >"$0.prompted" ;; esac
EOF
chmod +x "$tmp/coder"
status=0
"$check" "$b/echo.sgl" "$tmp/coder" >/dev/null 2>&1 || status=$?
[ "$status" -eq 2 ] || fail "old coder: exit $status"
[ ! -e "$tmp/coder.prompted" ] || fail 'old coder received a prompt'

if command -v winc >/dev/null; then
    winc plugin check "$here/sigil"
else
    echo 'winc is not installed, manifest not checked' >&2
fi
echo 'Sigil plugin: ok'
