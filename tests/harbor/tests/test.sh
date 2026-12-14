#!/bin/sh
set -eu
if test "$(cat /app/answer.txt)" = done; then
    echo 1 > /logs/verifier/reward.txt
else
    echo 0 > /logs/verifier/reward.txt
fi
