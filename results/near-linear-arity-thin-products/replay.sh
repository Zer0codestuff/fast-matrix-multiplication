set -euo pipefail
shasum -a256 -c SHA256SUMS
python3 -B verify.py|cmp - verified.json
echo BYTE_IDENTICAL
