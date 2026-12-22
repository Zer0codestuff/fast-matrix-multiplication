#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -B verify-exact.py | cmp - verified-exact.json
python3 -B verify-border.py | cmp - verified-border.json
printf 'Both exact coefficient replays matched.\n'
