#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
"${PYTHON:-python3}" -B verify.py | cmp - verified.json
echo BYTE_IDENTICAL
