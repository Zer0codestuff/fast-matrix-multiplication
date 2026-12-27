#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
py="${PYTHON:-python3}"
"$py" -B verify.py | cmp - verified.json
printf 'BYTE_IDENTICAL\n'
