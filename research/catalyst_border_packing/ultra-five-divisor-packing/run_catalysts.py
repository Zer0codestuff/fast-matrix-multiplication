#!/usr/bin/env python3
"""Replay the checkpoint plus every later catalyst verifier."""
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
subprocess.run([sys.executable,"-B",str(ROOT/"run_latest.py")],cwd=ROOT,check=True)
for prog in ("catalyst_words","catalyst_complete","catalyst_cancel"):
    raw=subprocess.check_output([sys.executable,"-B",str(ROOT/(prog+".py"))],cwd=ROOT)
    if raw!=(ROOT/(prog+".json")).read_bytes():raise SystemExit("FAILED: "+prog)
    print(prog+": OK")
print("All 23 certificates reproduced.")
