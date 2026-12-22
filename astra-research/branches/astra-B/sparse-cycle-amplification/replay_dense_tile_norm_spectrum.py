#!/usr/bin/env python3
"""Exact degree/Gram spectrum and coarse mean-zero invariance of NG(4,3)."""
from collections import Counter
from fractions import Fraction as F
from random import Random
import json
from pathlib import Path
rt=Path(__file__).parent
p=(rt/'replay_dense_tile_projective_norm.py').read_text();ns={'__file__':str(rt/'replay_dense_tile_projective_norm.py')}
exec(p[:p.index('G={(0,0)')],ns)
H=ns['actual'];n=ns['n'];B=ns['B'];w=ns['S'];R=Random(8929)
rows=[{v for u,v in H if u==a} for a in range(n)]
M=[[len(a&b) for b in rows] for a in rows]
eq=[0,1,B,(B-1)**2]
I=[[int(i==j) for j in range(n)] for i in range(n)]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def shift(A,v):return [[a-v*(i==j) for j,a in enumerate(r)] for i,r in enumerate(A)]
P=I
for p0 in eq:P=mm(shift(M,p0),P)
assert not any(x for r in P for x in r)
multiplicities={}
for lam in eq:
 P=I;f=1
 for p0 in eq:
  if p0!=lam:P=mm(shift(M,p0),P);f*=lam-p0
 t=F(sum(P[i][i] for i in range(n)),f)
 assert t.denominator==1 and t>=0;multiplicities[lam]=int(t)
assert sum(multiplicities.values())==n and multiplicities[(B-1)**2]==1
# K2,2 coarse square with fresh two-sided vertex gauges. Exercise the
# exact block sum preservation and many deterministic mean-zero vectors.
M0=2;q=2;edges=set()
for I0,J in [(0,0),(0,1),(1,0),(1,1)]:
 a=R.sample(range(n),n);b=R.sample(range(n),n)
 for i,j in H:edges.add((I0*n+a[i],J*n+b[j]))
rows=[{v for u,v in edges if u==a} for a in range(M0*n)]
assert all(len(a)==q*(B-1) for a in rows)
checks=0
for k in range(500):
 Y=[]
 for J in range(M0):
  y=[R.randrange(-17,18) for j in range(n-1)];Y.extend(y+[-sum(y)])
 V=[sum(Y[j] for j in row) for row in rows]
 assert all(sum(V[I0*n:(I0+1)*n])==0 for I0 in range(M0))
 assert sum(v*v for v in V)<=B*q*q*sum(y*y for y in Y)
 checks+=1
out={'exact_Gram_eigenvalues_with_mult':multiplicities,'coarse_mean_zero_replays':checks,'number_tile_vertices_per_side':n}
(rt/'DENSE-TILE-PROJECTIVE-NORM-EXPANDER-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
