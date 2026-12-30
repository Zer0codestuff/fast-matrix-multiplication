#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
python3 -B index_verify.py | cmp - index_verified.json
