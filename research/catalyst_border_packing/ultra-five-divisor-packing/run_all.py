#!/usr/bin/env python3
"""Replay every local certificate, including mixed-aspect and slack results."""
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
progs=("verify","saturated","single_target","transport","catalyst","batch","gap","single_gap",
       "fixed_parity","period","mixed","slice","convex","slack")
for prog in progs:
    out="results" if prog=="verify" else prog
    raw=subprocess.check_output([sys.executable,"-B",str(ROOT/(prog+".py"))],cwd=ROOT)
    if raw!=(ROOT/(out+".json")).read_bytes():raise SystemExit("FAILED: "+prog)
    print(prog+": OK")
print("All "+str(len(progs))+" certificates reproduced.")
