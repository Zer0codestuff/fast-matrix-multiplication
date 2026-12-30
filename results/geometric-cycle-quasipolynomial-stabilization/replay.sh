#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_path.py | cmp - path-replay.json
python3 -B verify_lattices.py | cmp - lattice-replay.json
printf 'Exact finite path, lattice, and border fixtures replayed.\n'
