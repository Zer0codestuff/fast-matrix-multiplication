#!/bin/bash
set -e -o pipefail
cd "$(dirname "$0")"
shasum -a256 -c SHA256SUMS
python3 -B verify.py|cmp - verified.json
printf 'BYTE_IDENTICAL\n'
