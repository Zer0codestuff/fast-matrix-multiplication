#!/usr/bin/env python3
"""Replay the complete 31-certificate local research checkpoint."""
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
subprocess.run([sys.executable,"-B",str(ROOT/"run_aspects.py")],cwd=ROOT,check=True)
for prog in ("catalyst_radical","catalyst_commuting","catalyst_rigidity","catalyst_centroid"):
    raw=subprocess.check_output([sys.executable,"-B",str(ROOT/(prog+".py"))],cwd=ROOT)
    if raw!=(ROOT/(prog+".json")).read_bytes():raise SystemExit("FAILED: "+prog)
    print(prog+": OK")
print("All 31 certificates reproduced.")
