#!/usr/bin/env python3
"""Replay the complete full-saturation catalyst research checkpoint."""
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
subprocess.run([sys.executable,"-B",str(ROOT/"run_radical.py")],cwd=ROOT,check=True)
for prog in ("catalyst_packet_count","catalyst_monoidal","catalyst_fixed_width"):
    raw=subprocess.check_output([sys.executable,"-B",str(ROOT/(prog+".py"))],cwd=ROOT)
    if raw!=(ROOT/(prog+".json")).read_bytes():raise SystemExit("FAILED: "+prog)
    print(prog+": OK")
print("All 34 certificates reproduced.")
