#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify_sharp.py | cmp - verified_sharp.json
python3 -B verify_six_sector.py | cmp - verified_six_sector.json
printf 'BYTE_IDENTICAL\n'
