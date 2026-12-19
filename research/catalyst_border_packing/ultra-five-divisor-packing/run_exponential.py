#!/usr/bin/env python3
"""Replay the complete 35-certificate matrix-resource catalyst checkpoint."""
from pathlib import Path
import subprocess
import sys
ROOT=Path(__file__).resolve().parent
subprocess.run([sys.executable,"-B",str(ROOT/"run_packet_count.py")],cwd=ROOT,check=True)
raw=subprocess.check_output([sys.executable,"-B",str(ROOT/"catalyst_exponential.py")],cwd=ROOT)
if raw!=(ROOT/"catalyst_exponential.json").read_bytes():raise SystemExit("FAILED: catalyst_exponential")
print("catalyst_exponential: OK")
print("All 35 certificates reproduced.")
