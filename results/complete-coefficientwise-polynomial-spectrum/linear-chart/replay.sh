#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 verify.py | cmp - verified.json
printf '%s\n' BYTE_IDENTICAL
