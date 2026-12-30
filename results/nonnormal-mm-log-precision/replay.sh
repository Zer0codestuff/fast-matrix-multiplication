#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
python3 -IB verify_nonnormal_schur_mm_log_precision.py | cmp - nonnormal-schur-mm-log-precision-replay.json
python3 -IB verify_defective_eigensystem_and_mm_reduction.py | cmp - defective-eigensystem-and-mm-reduction-replay.json
echo "PASS: nonnormal-mm-log-precision"
