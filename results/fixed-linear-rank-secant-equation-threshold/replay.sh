#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B verify.py | python3 -B -c '
from pathlib import Path
import sys
if sys.flags.optimize:
    raise RuntimeError("Run with assertions enabled")
got = sys.stdin.buffer.read()
if not got or got != Path("verified.json").read_bytes():
    raise SystemExit("Snapshot mismatch")
print("BYTE_IDENTICAL")
'
