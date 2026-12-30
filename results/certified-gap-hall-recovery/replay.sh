#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -IB verify.py
echo "PASS: certified-gap-hall-recovery"
