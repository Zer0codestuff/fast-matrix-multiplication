#!/usr/bin/env python3
"""Replay in a fresh interpreter, compare bytes and fail at the first mismatch."""
import hashlib
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
CASES={"verify":"results","saturated":"saturated","single_target":"single_target",
       "transport":"transport","catalyst":"catalyst","batch":"batch","gap":"gap",
       "single_gap":"single_gap","fixed_parity":"fixed_parity","period":"period"}
for prog,out in CASES.items():
    expected=(ROOT/(out+".json")).read_bytes()
    actual=subprocess.check_output([sys.executable,"-B",str(ROOT/(prog+".py"))],cwd=ROOT)
    if actual!=expected:raise SystemExit("output mismatch: "+prog)
    print(f"{prog}: OK  {hashlib.sha256(actual).hexdigest()}")
