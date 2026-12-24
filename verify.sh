#!/usr/bin/env bash
# One command that checks this repository. Exit 0 only if every step passes; the last line
# printed on success is `RESULT: PASS`. Requires Python 3.9 or later (standard library only).
set -euo pipefail
cd "$(dirname "$0")"
fail() { echo "FAIL: $*" >&2; exit 1; }
python3 verify.py || fail "verification failed"
python3 verify.py --self-test || fail "self-test failed"
echo "RESULT: PASS"
