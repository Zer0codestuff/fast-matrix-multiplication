#!/usr/bin/env python3
from pathlib import Path
from collections import Counter
from fractions import Fraction
import json
rt=Path(__file__).parent
db=json.loads((rt/'FANO-Q4-ENTROPY-PARTITIONS.json').read_text())
P,rows,d,z=db['partitions'],db['rows'],db['discrete'],db['zero']
out=[];bad=[]
def vec(row):
 a=[0]*len(P)
 for i,c in row:a[i]+=c
 return a
if __name__=="__main__":
 try:
  from sys import argv
  verify='--verify' in argv
  if not verify:
   import numpy as np
   from scipy.optimize import linprog
 except ModuleNotFoundError as e:raise SystemExit(str(e))
 Q=rt/'FANO-Q4-ENTROPY-SHANNON-CERTIFICATE.json'
 if verify:
  out=json.loads(Q.read_text())['certificates']
 else:
  xs=np.transpose([vec(r) for r in rows])
  for x in db['profiles']:
   vs=Counter(x['labels']);vs[d]-=3;vs[z]=0
   v=vec(vs.items())
   ans=linprog(np.zeros(len(rows)),A_eq=xs,b_eq=v,bounds=(0,None),method='highs')
   if not ans.success:
    bad.append(x['labels']);continue
   ls=[]
   for i,x_ in enumerate(ans.x):
    if x_>1e-10:
     c=Fraction(float(x_)).limit_denominator(1024)
     ls.append([i,c.numerator,c.denominator])
   out.append(dict(labels=x['labels'],combination=ls))
  Q.write_text(json.dumps(dict(certificates=out,not_certified=bad),indent=2)+"\n")
 for case in out:
  a=[Fraction(0)]*len(P)
  for i,n,k in case['combination']:
   assert n>0 and k>0
   for j,c in rows[i]: a[j]+=Fraction(n,k)*c
  vs=Counter(case['labels']);vs[d]-=3;vs[z]=0
  assert vec(vs.items())==a
 print("exact replay",len(out),"certified",len(db['profiles'])-len(out),"not certified",len(rows),"valid elementary rows")
