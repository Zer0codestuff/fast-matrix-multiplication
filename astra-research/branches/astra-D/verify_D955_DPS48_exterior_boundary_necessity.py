#!/usr/bin/env python3
"""Six trace words per vertex detect every single torus puncture."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import combinations
from verify_D948_DPS48_explicit_palette_torus import model,R,x,y
from scout_D950_DPS48_exterior_pair_invariants import rf,rstr

def main():
 P=model();res=[]
 NN=[x,R.constant(1),y,R.constant(1),x-1,y-1]
 DD=[R.constant(1),x,R.constant(1),y,y-1,x-1]
 goals=[rf(a,b)for a,b in zip(NN,DD)]
 for a in range(3):
  W=P[a][-1];F={}
  for i,j in combinations(range(32),2):
   U,V,d=W[i];u,v,e=W[j]
   v1=sum(t*p for t,p in zip(V,u));v2=sum(t*p for t,p in zip(v,U))
   A=rf(v1*v2,d*e)
   F.setdefault(rstr(A),[i,j])
  assert all(rstr(v) in F for v in goals)
  V=[dict(num_den=rstr(q),two_exterior_labels=F[rstr(q)])for q in goals]
  res.append(dict(vertex=a,trace_word_witnesses=V))
 st=json.dumps(res,indent=2)+'\n';f=Path('verify-D955-DPS48-exterior-boundary-necessity.json');f.write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),res,flush=True)
if __name__=='__main__':main()
