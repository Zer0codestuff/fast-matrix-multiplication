#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
check() {
    local got
    got=$(python3 -B "$1" | shasum -a 256 | cut -d' ' -f1)
    [[ "$got" == "$2" ]]
    printf 'Exact coefficient and rank replay passed: %s\n' "$1"
}
check verify_odd.py 7c3b0c8744c85a66306f4ef3d49a04fb711532f7335e197d13b3c05ed38d1bad
check verify_prime.py a7e960afb4ab2ad31d98476d8707cb7af22b6483ea484a5da0e516ec6388ecab
