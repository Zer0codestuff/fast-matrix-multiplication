#!/usr/bin/env python3
"""Prospect for a sharp rank-4 dual: diagonal plus all-ones cube."""
from itertools import combinations,product
from collections import defaultdict, Counter
import json
from pathlib import Path
from prepare_and_replay import bits
Q=Path(__file__).resolve().parent
def matmul(a,b,n):
 z=0;mask=(1<<n)-1
 for i in range(n):
  v=a>>(n*i)&mask
  for j in bits(v):z^=(b>>(n*j)&mask)<<(n*i)
 return z
def rank3(X):
 return len({a^b^c for a in (0,X[0]) for b in (0,X[1]) for c in (0,X[2])})==8
def trace3(a,b,c,n):
 return sum(1 for i,j,k in product(range(n),repeat=3) if a>>(n*i+j)&b>>(n*j+k)&c>>(n*k+i)&1)
def cube_sum(x,y,z,n):
 # Lift Xsum as the exact integer sum, not its bitwise XOR.
 Q=x,y,z
 return (sum(trace3(a,a,a,n) for a in Q)+sum(trace3(a,b,c,n) for a,b,c in product(Q,repeat=3)))%4
allr={}
for n in (2,3):
 V=list(range(1,1<<(n*n)));G=defaultdict(list)
 for x in V:G[matmul(x,x,n)].append(x)
 N=0;flat=0;rankpass=0;h=[]
 for D,L in G.items():
  for a,b,c in combinations(L,3):
   R=a,b,c;s=a^b^c
   if not rank3(R) or matmul(s,s,n)!=D:continue
   N+=1
   t=[trace3(x,y,z,n)%2 for x,y,z in product(R,repeat=3)]
   if len(set(t))!=1:continue
   flat+=1
   z=cube_sum(a,b,c,n)
   if (z-2*t[0])%4:
    print('HIT',n,R,t[0],z,flush=True)
    h.append((R,t[0],z))
    if len(h)>=20:break
  if len(h)>=20:break
 allr[n]={'rank3_equal_squares':N,'flat_active_cube':flat,'hits':h}
 print(n,N,flat,len(h),flush=True)
(Q/'rank4_diagonal_plus_trial_result.json').write_text(json.dumps(allr,indent=2)+'\n')
