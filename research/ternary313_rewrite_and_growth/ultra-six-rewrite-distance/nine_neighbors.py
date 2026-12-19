#!/usr/bin/env python3
"""Targeted nine-label continuations; never a complete radius-nine census."""
from eight_finish import *
import ast
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k]for k in "uvw"];M=[[bitset(v)for v in A]for A in T]
 G=[tuple(ast.literal_eval(s))for s in json.loads((D/"eight-complete.json").read_text())["exceptional"]]
 hits=set()
 for S in G:
  V=[eliminate(m[i]for i in S)for m in M]
  for j in range(313):
   if j not in S and sum(not remainder(m[j],B)for m,B in zip(M,V))>=2:
    hits.add(tuple(sorted((*S,j))))
 res={};win=[]
 for I in sorted(hits):
  z=trial(M,I)
  if z:res[str(I)]={"exterior":z};continue
  w=extend(M,I,8);res[str(I)]=w
  if "basis" in w:win.append(I)
 print(json.dumps({"scope":"all incidence-compatible one-slot extensions of the exceptional binary eight packets; not every nine-set","tested":len(hits),"cases":res,"compressions":win},indent=2))
if __name__=="__main__":main()
