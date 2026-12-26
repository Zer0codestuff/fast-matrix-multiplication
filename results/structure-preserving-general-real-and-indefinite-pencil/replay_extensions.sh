#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 verify_extensions.py | cmp - extensions-verified.json
printf '%s\n' BYTE_IDENTICAL
