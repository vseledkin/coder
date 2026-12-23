#!/bin/sh
# Check one Sigil file and print FILE:LINE:COLUMN-END: error: MESSAGE [CODE].
# Usage: check.sh FILE [CODER]
set -u
file=$1
coder=${2:-}
if [ -z "$coder" ]; then
    coder=$(command -v coder) || {
        echo 'coder is not on PATH. Choose a build in the Sigil plugin settings.' >&2
        exit 127
    }
fi
if [ ! -x "$coder" ]; then
    echo "Cannot run $coder. Build it, or choose another build in the Sigil plugin settings." >&2
    exit 127
fi

# Coder releases without the program command read "program check FILE" as a
# chat prompt and send a paid model request. --help never does, so ask first.
case $("$coder" program --help </dev/null 2>/dev/null) in
*' program '*'<COMMAND>'*) ;;
*)
    echo "$coder has no program command. Choose a newer build in the Sigil plugin settings." >&2
    exit 2
    ;;
esac

out=$("$coder" program check "$file" </dev/null 2>&1)
status=$?
if [ "$status" -eq 0 ]; then
    printf '%s\n' "$out"
    exit 0
fi

json='^{"code":"\(SG[0-9]*\)","message":"\(.*\)","span":{"start":\([0-9]*\),"end":\([0-9]*\),"line":\([0-9]*\),"column":\([0-9]*\)},"witness":\(.*\)}$'
fields=$(printf '%s\n' "$out" | sed -n "s/$json/\\5 \\3 \\4 \\1 \\7 \\2/p" | head -n 1)
if [ -z "$fields" ]; then
    # Faults found before parsing, such as invalid UTF-8, carry no position.
    printf '%s\n' "$out" >&2
    exit "$status"
fi
read -r line start end code witness message <<EOF
$fields
EOF
# Winc counts columns in bytes and Sigil in characters, so use the byte span.
before=0
[ "$line" -eq 1 ] || before=$(head -n "$((line - 1))" "$file" | wc -c)
column=$((start - before + 1))
[ "$witness" = null ] || message="$message (witness $witness)"
printf '%s:%s:%s-%s: error: %s [%s]\n' "$file" "$line" "$column" "$((end - before + 1))" "$message" "$code"
exit "$status"
