#!/usr/bin/env python3
"""Replay 36 local matrix-product catalyst certificates."""
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
subprocess.run([sys.executable,"-B",str(ROOT/"run_exponential.py")],cwd=ROOT,check=True)
raw=subprocess.check_output([sys.executable,"-B",str(ROOT/"catalyst_polynomial.py")],cwd=ROOT)
if raw!=(ROOT/"catalyst_polynomial.json").read_bytes():raise SystemExit("FAILED: catalyst_polynomial")
print("catalyst_polynomial: OK")
print("All 36 certificates reproduced.")
