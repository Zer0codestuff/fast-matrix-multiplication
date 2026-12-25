#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 verify.py | cmp - verified.json
printf "BYTE_IDENTICAL\n"
