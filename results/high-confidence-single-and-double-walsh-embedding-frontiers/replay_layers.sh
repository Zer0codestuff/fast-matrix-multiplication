#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
cmp -s verified_layers.json <(python3 -B verify_layers.py)
echo BYTE_IDENTICAL
