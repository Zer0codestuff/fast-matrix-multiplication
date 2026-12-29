#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
"${PYTHON:-python3}" -B verify.py | cmp - verified.json
printf "%s\n" BYTE_IDENTICAL
