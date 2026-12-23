#!/usr/bin/env bash
set -e -o pipefail
cd -- "$(dirname -- "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_local.py | cmp - verified-local.json
python3 -B verify_eleven.py | cmp - verified-eleven.json
