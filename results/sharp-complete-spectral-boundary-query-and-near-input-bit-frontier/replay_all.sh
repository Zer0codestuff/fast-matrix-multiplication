#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shasum -c SHA256SUMS
echo '== normal-complete-support =='
(cd normal-complete-support && bash replay.sh)
echo '== nonnormal-lower =='
(cd nonnormal-lower && bash replay.sh)
echo '== polar-filter-foundation =='
(cd polar-filter-foundation && bash replay.sh)
echo '== closed-threshold-lower =='
(cd closed-threshold-lower && bash replay.sh)
echo '== radial-inverse-accuracy =='
(cd radial-inverse-accuracy && bash replay.sh)
echo '== convex-hull-boundary =='
(cd convex-hull-boundary && bash replay.sh)
echo '== polynomial-offline-arithmetic =='
(cd polynomial-offline-arithmetic && bash replay.sh)
echo '== ordinary-grid-bit-compiler =='
(cd ordinary-grid-bit-compiler && bash replay.sh)
