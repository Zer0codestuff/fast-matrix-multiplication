#!/usr/bin/env bash
# Usage: PATH=<pinned Lean bin>:$PATH bash replay.sh /absolute/pinned/mathlib /absolute/new/build-dir [jobs]
set -euo pipefail
ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
MATHLIB="$(cd -- "$1" && pwd)"
BUILD="$(python3 -B -c 'import pathlib,sys; print(pathlib.Path(sys.argv[1]).resolve())' "$2")"
JOBS="${3:-3}"
test ! -e "$BUILD"
test "$(git -C "$MATHLIB" rev-parse HEAD)" = bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04
(cd "$ROOT"; sha256sum -c SHA256SUMS)
cd "$MATHLIB"
lake env lean --version | grep -F 'version 4.38.0-rc2' | grep -F 'f0762daa887268d43a6198ba4c4eed7f8e3ad59b'
lake env python3 -B "$ROOT/build.py" "$ROOT/src" "$BUILD" "$JOBS"
