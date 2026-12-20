#!/usr/bin/env python3
"""Independent vectorized ambient rank-one decision; then match a missing literal vertex."""
from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
import numpy as np
import json
N='strassen_nested_quota4_ten_d6_s12'
F=[tuple(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
C=[list(map(int,l.split()))[6:16] for l in open('strassen_nested_quota4_ten_complete_codes_m0.txt').read().splitlines()[1:]]
assert C[198]==[1,2,3,4,5,7,8,9,10,12]
assert [a^b for a,b in [(2,5),(3,4),(2,8),(3,9),(4,8),(5,9)]]==[7,7,10,10,12,12]
def bit(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def emb(Q):
 R=[0]*16
 for j,(A,B,c) in enumerate(F):
  for k in bit(Q[j]):
   i,h=divmod(k,4)
   for e in bit(A):R[4*i+e]^=B<<(4*h)
 return R
R=[];U=[];P=[]
n=0
for l in open(N+'_exact_native_triangle_bank_m0.txt'):
 n+=1
 if not l.startswith('253 '):continue
 q,p,r,*S=map(int,l.split());S,V=S[:7],S[7:];assert r in (2,3) and len(V)==7
 R.append(emb(S));U.append(V);P.append(p)
assert n==1394820 and len(R)==22742
R=np.asarray(R,dtype=np.uint16);U=np.asarray(U,dtype=np.uint64);P=np.asarray(P,dtype=np.uint8)
S=[];D=defaultdict(set)
for l in open(N+'_code198_exact_star_m0.txt'):
 if not l.startswith('match '):continue
 trial,q,g,a,b,t0,t1,t2,*X=map(int,l.split()[1:]);assert q==253
 A=list(zip(X[0:12:2],X[1:12:2]));G=X[12:];assert len(G)==7
 S.append((g,(t0,t1,t2),A,G))
 for i,j in combinations(range(6),2):
  if i//2!=j//2:D[g].add(tuple(sorted((A[i],A[j]))))
assert len(S)==8064 and len(D)==36 and sum(map(len,D.values()))==21248
def dy(a):
 return np.asarray([a[1] if a[0]>>j&1 else 0 for j in range(16)],dtype=np.uint16)
Q={}
checks=exact=0
for g,V in D.items():
 g0,g4,g6=[(g>>(6*x)&63)-1 for x in range(3)]
 v=((U[:,0]>>g0)&1)!=0;v&=((U[:,4]>>g4)&1)!=0;v&=((U[:,6]>>g6)&1)!=0
 R0,U0,P0=R[v],U[v],P[v];Checks=len(R0)*len(V);checks+=Checks
 for a,b in V:
  Z=R0^dy(a)^dy(b)
  d=np.bitwise_or.reduce(Z,axis=1)
  valid=(d!=0)&np.all((Z==0)|(Z==d[:,None]),axis=1)
  pos=np.flatnonzero(valid)
  exact+=len(pos)
  d1=Z[pos]
  A=((d1!=0)*np.asarray([1<<j for j in range(16)],dtype=np.uint16)).sum(axis=1)
  Q[g,a,b]=[(((int(a),int(b))),int(P0[u]),tuple(map(int,U0[u]))) for a,b,u in zip(A,d[pos],pos)]
assert checks==63399296 and exact==496
H=Counter();raw_pair_matches=p_matches=0
for g,t,A,V in S:
 none=0
 for e,f in ((0,1),(0,2),(1,2)):
  good=False
  for i in range(2):
   x=Q[(g,*sorted((A[2*e],A[2*f+i])))]
   y=Q[(g,*sorted((A[2*e+1],A[2*f+(i^1)])))]
   for a,p,M in x:
    for b,r,N1 in y:
     if a!=b:continue
     raw_pair_matches+=1
     if p^r!=t[e]^t[f]:continue
     p_matches+=1
     if all(m&n&v for m,n,v in zip(M,N1,V)):good=True
  none+=not good
 H[none]+=1
assert H=={3:8064}
res={'stars':len(S),'heavies':len(D),'pair_queries':sum(map(len,D.values())),'ambient_rank_one_tests':checks,'literal_rank_one_results':exact,'unfiltered_common_literal_matches':raw_pair_matches,'covariance_compatible_common_literal_matches':p_matches,'missing_corner_hist':dict(H)}
Path(N+'_code198_full_corner_verify_m0.json').write_text(json.dumps(res,indent=1)+'\n')
print(res)
