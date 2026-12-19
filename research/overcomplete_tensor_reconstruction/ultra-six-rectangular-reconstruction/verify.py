#!/usr/bin/env python3
"""Replay and checksum the exact rectangular reconstruction packet."""
import hashlib,json,subprocess,sys
from pathlib import Path
D=Path(__file__).resolve().parent
def main():
 for fname,fout in (("examples","results"),("one_bridge","one-bridge"),("stronger_bound","stronger-bound"),("binary_extension","binary-extension")):
  a=subprocess.check_output([sys.executable,"-B",fname+".py"],cwd=D)
  assert json.loads(a)==json.loads((D/(fout+".json")).read_bytes()),fname
  print("PASS "+fname,flush=True)
 for ln in (D/"SHA256SUMS").read_text().splitlines():
  h,p=ln.split("  ",1);assert hashlib.sha256((D/p).read_bytes()).hexdigest()==h,p
 print("PASS checksums")
if __name__=="__main__":main()
