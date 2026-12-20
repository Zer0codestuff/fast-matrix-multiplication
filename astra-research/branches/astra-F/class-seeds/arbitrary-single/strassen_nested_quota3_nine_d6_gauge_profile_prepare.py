#!/usr/bin/env python3
"""Input for code embeddings with shared inner-gauge rank profiles on surviving triple cells."""
import json
from itertools import product,combinations
from pathlib import Path
from strassen_nested_quota3_nine_code_utility import bits,xor,rank
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()]
F=D[:7];gs=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
J=json.load(open('strassen_nested_quota3_nine_full_codes.json'))['orbits']
Z=json.load(open('strassen_nested_quota3_nine_d6_triple_live_codes.json'))['cells']
A={tuple(f):(i,w) for i,f,w,d,s in json.load(open('strassen_nested_quota3_nine_d6_filtered_geometry_m0.json'))['orbits']}
G={}
for l in open('strassen_nested_quota3_nine_d6_gauge_export_m0.txt'):
 t,*x=l.split();x=list(map(int,x))
 if t=='geometry':
  f=tuple(x[:7]);i,w=A[f];G[i]=(f,{},{});assert w==x[7]
 elif t=='line':
  key=tuple(x[:3]);g=G[i][1]
  g[key]=tuple(a|b for a,b in zip(g.get(key,[0]*7),x[3:]))
 elif t=='pair':
  k=x[0];g=G[i][2];assert k not in g;g[k]=x[1:]
E=json.load(open('strassen_nested_quota3_nine_d6_rank3_outer_incidence_bound.json'))
P=E['maximal_rank_profiles'];B={tuple(f):mask for f,w,mask in E['orbits']}
def dy(a,b):return xor(b<<(4*j) for j in bits(a))
RG=[]
for g in gs:
 v=[dy(a,b) for a,b,c in g]
 RG.append([rank((d>>(4*j))&15 for j in range(4)) for d in (xor(v[i] for i in bits(m)) for m in range(128))])
def coords(L):
 P={}
 for a in L:
  x=a;v=1<<len(P)
  while x:
   k=x.bit_length()-1
   if k not in P:P[k]=(x,v);break
   b,u=P[k];x^=b;v^=u
 def R(x):
  z=0
  while x:
   a,b=P[x.bit_length()-1];x^=a;z^=b
  return z
 return [R(v) for v in L]
with open('strassen_nested_quota3_nine_d6_gauge_profile_m0.in','w') as f0:
 print(len(P),file=f0)
 for p in P:print(*p,file=f0)
 K=sorted({c for i,c,m,t in Z})
 print(len(K),file=f0)
 for i in K:
  a=J[i];Q=a['quotient'];bx={v:[j for j,u in enumerate(Q) if u==v] for v in set(Q)}
  L=[[(1<<i)|(1<<j) for i,j in combinations(v,2)] for v in bx.values() if len(v)==3]
  assert all(len(t)==3 for t in L)
  t2,t3=a['weight2'],a['weight3']
  print(i,len(t2),len(t3),len(L),*a['formal_image_basis'],*t2,*t3,*[u for f in L for u in f],file=f0)
 X=sorted({i for i,c,m,t in Z});print(len(X),file=f0)
 for i in X:
  f,LM,PM=G[i];codes=[c for g,c,m,t in Z if i==g]
  print(i,A[f][1],B[f],len(LM),len(PM),len(codes),*codes,file=f0)
  for key,val in sorted(LM.items()):print(*key,*val,file=f0)
  for j,val in sorted(PM.items()):print(j,*val,file=f0)
  L=[(e,p) for e in range(7) for p in bits(f[e])]
  Z0=coords([dy(F[e][2],p) for e,p in L])
  for e in range(7):
   zz=[u for (j,p),u in zip(L,Z0,strict=True) if e==j]
   R=[[0]*4 for _ in range(1<<len(zz))];all0=0
   for g,T in enumerate(gs):
    D0={c:j for j,(a,b,c) in enumerate(T)}
    if any(p not in D0 for p in bits(f[e])):continue
    ix=[D0[p] for p in bits(f[e])];all0|=1<<g
    for m in range(128):
     pat=sum((m>>x&1)<<j for j,x in enumerate(ix))
     for q in range(RG[g][m],4):R[pat][q]|=1<<g
   print(all0,file=f0)
   for lam in range(1,64):
    p=sum(((lam&u).bit_count()%2)<<j for j,u in enumerate(zz))
    print(*R[p],file=f0)
print('targeted cases',len(Z),'geometry',len(X),'codes',len(K))
