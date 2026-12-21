#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
shasum -a 256 -c SHA256SUMS
(cd cycle-mask-review; python3 -B verify_cycle_v2.py | cmp - verified-v2.json)
(cd oblique-cycle-review; python3 -B verify_oblique.py | cmp - verified.json)
(cd prime-cycle-review; python3 -B verify_paths_v2.py | cmp - replay-v2.json)
printf '%s\n' 'All three exact replays matched.'
