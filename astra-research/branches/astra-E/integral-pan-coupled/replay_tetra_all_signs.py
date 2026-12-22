#!/usr/bin/env python3
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from cluster_koszul import assemble,C,koszul
from triple_koszul import reduce
from itertools import product
import json
f=next(json.loads(l)for l in open('tetra-short.log')if l.startswith('{"name"')and json.loads(l)['d']==5)
V={int(k):{int(i):x for i,x in u.items()}for k,u in f['V'].items()}
p=101
for tail in product((1,-1),repeat=3):
 Q,n=assemble(C['tetra'],(1,*tail))
 J=[reduce([t[a]for t in Q],n,p)for a in range(3)]
 R=[]
 for A,B,C1 in Q:
  Z={}
  for k,x in A.items():
   for i,y in V[k].items():Z[i]=Z.get(i,0)+x*y
  R.append([Z,B,C1])
 k=koszul(R,[list(range(5)),J[1],J[2]],p,2)
 print(json.dumps(dict(signs=(1,*tail),dims=list(map(len,J)),rank=k,lower=(k+5)//6,upper=64)),flush=True)
 assert k>6*63
