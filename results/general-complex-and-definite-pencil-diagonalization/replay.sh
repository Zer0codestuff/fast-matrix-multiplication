#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
printf "\nschur-qz\n"
bash schur-qz/replay.sh
printf "\ndiagonalization\n"
bash diagonalization/replay.sh
printf "\ndefinite-repair\n"
bash definite-repair/replay.sh
printf "\nmatmul-converse\n"
bash matmul-converse/replay.sh
