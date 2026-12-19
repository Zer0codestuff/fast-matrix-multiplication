#!/bin/sh
set -eu
cd "$(dirname "$0")"
shasum -c SHA256SUMS
python3 -B replay.py --verify
python3 -B replay_native.py
