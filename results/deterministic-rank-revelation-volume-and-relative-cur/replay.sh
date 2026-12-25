#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 verify_coordinate.py | cmp - coordinate-verified.json
python3 verify_volume.py | cmp - volume-verified.json
python3 verify_cur.py | cmp - cur-verified.json
echo BYTE_IDENTICAL
