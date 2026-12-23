#!/bin/bash
set -e -o pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify.py | cmp - verified.json
python3 -B verify_distinct.py | cmp - verified-distinct.json
python3 -B verify_collisions.py | cmp - verified-collisions.json
printf "BYTE_IDENTICAL\n"
