set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
for s in covariance tree pruning oracle gradient chain flat spectral boundary boundary_gradient; do
  python3 -B "${s}_verify.py" | cmp - "${s}_verified.json"
done
echo BYTE_IDENTICAL
