#!/usr/bin/env python3
"""Find exterior integer contractions reading the individual incidence torus coordinates."""
from pathlib import Path
import numpy as np,json
from itertools import combinations,product
from verify_D948_DPS48_explicit_palette_torus import model,R,x,y
def rf(A,B):
 if not A:return R.constant(0),R.constant(1)
 g=A.gcd(B);A//=g;B//=g
 k=B.leading_coefficient()
 return A/k,B/k
def rstr(W):return tuple(str(v)for v in W)
def main():
 P=model();ends=[];D=[]
 for a in range(3):
  W=P[a][-1];K={}
  for i,j in combinations(range(32),2):
   U,V,d=W[i];u,v,e=W[j]
   K[i,j]=rf(sum(a*b for a,b in zip(V,u))*sum(a*b for a,b in zip(v,U)),d*e)
  D.append(K)
 for a in range(3):
  F={}
  for b in [(a+1)%3,(a-1)%3]:
   for i,j in D[a]:
    q,r=D[a][i,j];v,w=D[b][i,j]
    if v!=w or q.total_degree()<=0 and r.total_degree()<=0:continue
    F.setdefault(rstr((q,r)),[]).append([i,j,b])
  print('vertex',a,len(F),flush=True)
  for k,v in sorted(F.items()):print(k,len(v),v[0],flush=True)
  ends.append(dict(vertex=a,by_isolated_cross_ratios=[dict(num=k[0],den=k[1],triples=v)for k,v in sorted(F.items())]))
 f=Path('scout-D950-DPS48-exterior-pair-invariants.json');f.write_text(json.dumps(ends,indent=2)+'\n')
if __name__=='__main__':main()
