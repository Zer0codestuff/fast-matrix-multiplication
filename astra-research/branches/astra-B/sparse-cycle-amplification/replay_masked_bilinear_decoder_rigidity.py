#!/usr/bin/env python3
"""Finite exact heavy-row filtering and approximate sparse+low-rank elimination."""
from collections import Counter
from fractions import Fraction as F
from itertools import product,combinations
from math import ceil
from pathlib import Path
import json
rt=Path(__file__).parent
E=list(product(range(5),range(6)));m=len(E);w=2;h=2
V=[(F(1),F(1)) if i==0 else (F(1),F(0)) if i%2 else (F(0),F(1)) for i in range(m)]
terms=[]
for i,(a,b) in enumerate(E):
 for l in range(w):
  # Two terms on the same literal pair. Dense broadcasts cancel; one small
  # residual is cancelled in the other term's sparse part, not its residual.
  x=[int(j==i)+F(int(j==0),3) for j in range(m)]
  r=[F(int(j==i),200+7*l) for j in range(m)]
  v=[u[(i+l)%2] for u in V]
  xx=[-F(int(j==0),3)-r[j] for j in range(m)]
  terms.extend([(a,b,l,x,v,r),(a,b,l,xx,[-u for u in v],[0]*m)])

def coeff(D):
 out=Counter()
 for a,b,l,d in D:
  for i,t in enumerate(d):
   if t:out[a*w+l,b*w+l,i]+=t
 return {key:v for key,v in out.items() if v}
def serial(g):
 a,b,l,s,c,z=g
 return a,b,l,[x+y+r for x,y,r in zip(s,c,z)]
C=[serial(g) for g in terms]
goal={(a*w+l,b*w+l,i):1 for i,(a,b) in enumerate(E) for l in range(w)}
assert coeff(C)==goal
occ=[sum(bool(g[3][i]) for g in terms) for i in range(m)]
M=sum(occ);D0=ceil(F(10*M,m));heavy={i for i,o in enumerate(occ) if o>D0}
assert heavy=={0} and len(heavy)<=m/10
G=[sum(abs(g[3][i]) for g in C) for i in range(m)];G0=sum(G)
z=[sum(abs(g[5][i]) for g in terms) for i in range(m)];Z0=sum(z)
W=[G[i]+(G0/Z0)*z[i] for i in range(m)];U=[tuple(y/W[i] for y in V[i]) for i in range(m)]
keep=[i for i in range(m) if i not in heavy]
det=lambda a,b:a[0]*b[1]-a[1]*b[0]
a,b=max(combinations(keep,2),key=lambda q:abs(det(U[q[0]],U[q[1]])));J=(a,b)
assert det(U[a],U[b]);K=[i for i in keep if i not in J]
B={}
for i in K:
 u=det(U[i],U[b])/det(U[a],U[b]);v=det(U[a],U[i])/det(U[a],U[b]);assert abs(u)<=1 and abs(v)<=1
 B[i]=(u*W[i]/W[a],v*W[i]/W[b]);assert sum(abs(c)*W[j] for j,c in zip(J,B[i]))<=h*W[i]
 assert all(V[i][r]==sum(c*V[j][r] for j,c in zip(J,B[i])) for r in range(h))
def P(c):return [c[i]-sum(x*c[j] for j,x in zip(J,B[i])) for i in K]
S=Counter()
Cp=[(*g[:3],P(g[3])) for g in C]
Sp=[(*g[:3],P(g[3])) for g in terms]
Zp=[(*g[:3],P(g[5])) for g in terms]
for i,g in enumerate(terms):
 assert not any(P(g[4]));assert all(t==u+v for t,u,v in zip(Cp[i][3],Sp[i][3],Zp[i][3]))
 S['annihilated_broadcast_columns']+=1
helpers=[j for j,t in enumerate(terms) if any(t[3][i] for i in J)]
assert len(helpers)<=h*D0
for k,i in enumerate(K):
 a0,b0=E[i]
 for l in range(w):
  assert coeff(Cp)[a0*w+l,b0*w+l,k]==1
  S['own_diagonal_preserved']+=1
 gc=sum(abs(g[3][k]) for g in Cp);sz=sum(abs(g[3][k]) for g in Zp);sg=sum(abs(g[3][k]) for g in Sp)
 assert sz<=(1+h)*W[i]*Z0/G0 and sg<=gc+sz<=((1+h)*W[i])*(1+Z0/G0)
 S['residual_and_sparse_growth_bounds']+=1
out={**S,'heavy_rows_removed':len(heavy),'low_occupancy_pivots':len(J),'bounded_helper_columns':len(helpers),'initial_sparsity':M}
(rt/'MASKED-BILINEAR-DECODER-RIGIDITY-GROWTH-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
