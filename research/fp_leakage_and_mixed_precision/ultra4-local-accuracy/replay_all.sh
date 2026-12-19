#!/bin/sh
set -eu
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B finite.py --verify
python3 -B half.py --verify
python3 -B replay_native.py
python3 -B replay_half_native.py
