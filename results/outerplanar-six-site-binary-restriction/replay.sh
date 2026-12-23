#!/usr/bin/env bash
set -e -o pipefail
cd -- "$(dirname -- "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_prime.py | cmp - verified-prime.json
