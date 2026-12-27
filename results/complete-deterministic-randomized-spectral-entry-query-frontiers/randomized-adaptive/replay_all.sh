#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
bash replay.sh
python3 -B verify_budget.py | cmp - verified_budget.json
echo BUDGET_BYTE_IDENTICAL
