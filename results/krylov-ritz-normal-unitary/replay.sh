#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
rows=[line.split('  ',1) for line in Path('SHA256SUMS').read_text().splitlines()]
assert all(sha256(Path(name).read_bytes()).hexdigest()==digest for digest,name in rows)
assert sorted(name for _,name in rows)==sorted(p.name for p in Path('.').iterdir() if p.name!='SHA256SUMS')
print('manifest and exact membership PASS')
PY
scratch=$(mktemp -d)
trap 'rm -f -- "$scratch"/normal.json "$scratch"/real_dyadic.json "$scratch"/unitary.json; rmdir -- "$scratch"' EXIT
for name in normal real_dyadic unitary; do
  python3 "verify_$name.py" > "$scratch/$name.json"
  cmp "$scratch/$name.json" "replay_$name.json"
  printf '%s exact replay PASS\n' "$name"
done
