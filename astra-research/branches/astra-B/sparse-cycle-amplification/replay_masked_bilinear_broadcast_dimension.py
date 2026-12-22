#!/usr/bin/env python3
"""Exact weighted broadcast elimination and own-block interface fixtures."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import random,json
from pathlib import Path
rt=Path(__file__).parent
R=random.Random(995731);S=Counter()

def dot(a,b):return sum(u*v for u,v in zip(a,b))
for h,sqrt_h in [(1,1),(4,2),(9,3),(16,4)]:
 # D-optimal weights on ±coordinate vertices: M=I/h and all other rows
 # are exact unit points with all ±1/sqrt(h) entries (uniform leverage h).
 a=[tuple(sign*int(j==l) for j in range(h)) for l,sign in product(range(h),(-1,1))]
 a.extend(tuple(F(R.choice((-1,1)),sqrt_h) for _ in range(h)) for _ in range(75))
 J=range(2*h);G=[F(R.randrange(1,13),R.randrange(1,17)) for _ in a]
 W=[tuple(z*g for z in v) for v,g in zip(a,G)]
 for mode in ('exact','varied_gram'):
  # Chosen sparse weights replace the exact Gram by a uniformly comparable
  # augmented Gram (each summand independently in [1/2,3/2] original mass).
  nu=[F(1,2*h) if mode=='exact' else F(R.randrange(1,4),4*h) for j in J]
  diag=[nu[2*l]+nu[2*l+1] for l in range(h)]
  assert all(F(1,2*h)<=x<=F(3,2*h) for x in diag) and sum(nu)<=F(3,2)
  for i,v in enumerate(a):
   assert h*dot(v,v)<=h
   beta=[nu[j]*sum(v[l]*a[j][l]/diag[l] for l in range(h))*G[i]/G[j] for j in J]
   assert all(sum(beta[j]*W[j][l] for j in J)==W[i][l] for l in range(h))
   assert sum(abs(beta[j])*G[j] for j in J)<=2*sqrt_h*G[i]
   if mode=='exact' and i not in J: assert sum(abs(beta[j])*G[j] for j in J)==sqrt_h*G[i]
   S['exact_weighted_row_reconstructions']+=1

# Actual exact selected dot coefficient formula whose each output column is
# one anchor plus a shared 2-dimensional space. Add opposite pure broadcasts
# of the same monomial to preserve identity, so their removal is tested.
E=[(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)];nA=3;nB=2;w=2;m=len(E);h=2
V=[[1,0],[0,1],[1,1],[1,-1],[F(1,2),F(-1,2)],[F(-1,2),F(1,2)]]
terms=[]
for edge,(i,j) in enumerate(E):
 for l in range(w):
  a=[int(t==i*w+l) for t in range(nA*w)];b=[int(t==j*w+l) for t in range(nB*w)]
  f=(edge+l)%h;x=[v[f] for v in V];c=[int(e==edge)+x[e] for e in range(m)]
  terms.extend([(a,b,c,edge),(a,b,[-y for y in x],None)])

def coeff(D):
 T=Counter()
 for a,b,c,*_ in D:
  for i,j,e in product(range(len(a)),range(len(b)),range(len(c))):
   if a[i] and b[j] and c[e]:T[i,j,e]+=a[i]*b[j]*c[e]
 return {key:v for key,v in T.items() if v}
goal={(i*w+l,j*w+l,e):1 for e,(i,j) in enumerate(E) for l in range(w)}
assert coeff(terms)==goal
J=[0,1];K=list(range(2,m));P=[(i,V[i][0],V[i][1]) for i in K]
D1=[(a,b,[c[i]-x*c[0]-y*c[1] for i,x,y in P],f) for a,b,c,f in terms]
for (a,b,c,f),(a1,b1,c1,f1) in zip(terms,D1):
 assert a==a1 and b==b1 and f==f1
 if f is None:assert not any(c1);S['pure_broadcast_gates_annihilated']+=1
 elif f in K:assert sum(bool(v) for v in c1)==1 and c1[K.index(f)]==1;S['remaining_anchored_gates_private']+=1
T1=coeff(D1)
for e,i in enumerate(K):
 a,b=E[i]
 for l,r in product(range(w),repeat=2):assert T1.get((a*w+l,b*w+r,e),0)==int(l==r);S['own_edge_coefficient_checks']+=1
assert any(v<0 for v in T1.values())

def growth(a,b,c):return [sum(abs(co[e])*sum(map(abs,x))*sum(map(abs,y)) for x,y,co,*_ in c) for e in range(a)]
G=growth(m,None,terms);Gp=growth(len(K),None,D1)
for e,(i,x,y) in enumerate(P):assert Gp[e]<=G[i]+abs(x)*G[0]+abs(y)*G[1]
S['quotient_growth_triangle_checks']=len(K)
(rt/'MASKED-BILINEAR-BROADCAST-DIMENSION-GROWTH-REPLAY.json').write_text(json.dumps(S,indent=2)+'\n');print(S)
