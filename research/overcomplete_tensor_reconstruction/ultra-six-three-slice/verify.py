#!/usr/bin/env python3
"""Replay every local three-slice artifact and compare exact JSON."""
import hashlib,json,subprocess,sys
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
 for file,js in [("witnesses","generic-witnesses"),("replay","recovered-examples"),("algebraic_output","algebraic-decomposition"),("endpoint","endpoint-examples"),("endpoint_k1","rank-five"),("gap","gap-examples")]:
  r=subprocess.check_output([sys.executable,"-B",file+".py"],cwd=D)
  assert json.loads(r)==json.loads((D/(js+".json")).read_bytes()),file
  print("PASS "+file,flush=True)
 for ln in (D/"SHA256SUMS").read_text().splitlines():
  h,p=ln.split("  ",1);assert hashlib.sha256((D/p).read_bytes()).hexdigest()==h,p
 print("PASS checksums")
if __name__=="__main__":main()
