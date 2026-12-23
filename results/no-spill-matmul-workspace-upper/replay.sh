#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
python3 -B scalar-trace/verify.py | cmp - scalar-trace/verified.json
cat verified.json scalar-trace/verified.json
