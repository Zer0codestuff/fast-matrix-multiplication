#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -c SHA256SUMS
echo '== cg-precision-upper-and-error-models =='
(cd cg-precision-upper-and-error-models && bash replay.sh)
echo '== cg-actual-rne-lower =='
(cd cg-actual-rne-lower && bash replay.sh)
echo '== cg-fma-order-robustness =='
(cd cg-fma-order-robustness && bash replay.sh)
echo '== randomized-general-backward-error-lower =='
(cd randomized-general-backward-error-lower && bash replay.sh)
