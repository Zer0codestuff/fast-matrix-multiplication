#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 verify.py | cmp - verified.json
printf 'SPD BYTE_IDENTICAL\n'
python3 verify_semidefinite.py | cmp - semidefinite-verified.json
printf 'PSD BYTE_IDENTICAL\n'
python3 verify_rank_sensitive.py | cmp - rank-sensitive-verified.json
printf 'RANK SENSITIVE BYTE_IDENTICAL\n'
