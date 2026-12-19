#!/usr/bin/env python3
"""Replay all 27 fixed-resource matrix multiplication certificates."""
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
subprocess.run([sys.executable,"-B",str(ROOT/"run_catalysts.py")],cwd=ROOT,check=True)
for prog in ("catalyst_aspects","catalyst_spectrum","catalyst_nongrid","catalyst_peeling"):
    raw=subprocess.check_output([sys.executable,"-B",str(ROOT/(prog+".py"))],cwd=ROOT)
    if raw!=(ROOT/(prog+".json")).read_bytes():raise SystemExit("FAILED: "+prog)
    print(prog+": OK")
print("All 27 certificates reproduced.")
