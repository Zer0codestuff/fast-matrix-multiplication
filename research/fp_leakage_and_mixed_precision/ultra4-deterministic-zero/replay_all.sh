#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B verify_witnesses.py
python3 -B full_binary16.py --verify
python3 -B mixed.py --verify
