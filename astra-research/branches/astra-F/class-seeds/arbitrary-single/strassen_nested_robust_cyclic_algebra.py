#!/usr/bin/env python3
"""Robust integral projects: exact invariant-subspace count over F2."""
from pathlib import Path
from itertools import combinations,product
import sys,json
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from fractions import Fraction as Q

def mul(A,B,n=4):return tuple(sum(A[n*i+k]*B[n*k+j] for k in range(n)) for i,j in product(range(n),repeat=2))
def pure(t,m):return mul(mul(t[m],t[(m+1)%3]),t[(m+2)%3])
def val(f,p=2):
 f=Q(f)
 if not f:return 99999
 a,b=abs(f.numerator),f.denominator;v=0
 while a%p==0:a//=p;v+=1
 while b%p==0:b//=p;v-=1
 return v

def mask(A):
 assert all(val(x)>=0 for x in A)
 return sum((x.numerator&1)<<j for j,t in enumerate(A) for x in [Q(t)])

def act(M,x):return sum(((x&(M>>(4*j)&15)).bit_count()%2)<<j for j in range(4))
def span(A):
 s={0}
 for x in A:s|={x^y for y in s}
 return frozenset(s)
subspaces=sorted({w for d in (1,2,3) for A in combinations(range(1,16),d) if len(w:=span(A))==1<<d},key=lambda x:(len(x),sorted(x)))
assert len(subspaces)==65

def rank1(M):return len({M>>(4*j)&15 for j in range(4)}-{0})<=1

ANS=[]
for name,rows in catalog():
 ids=[i for i,t in enumerate(rows) if sum(min(val(v) for v in x) for x in t)>=0]
 if len(ids)!=32:continue
 S=[]
 for m in range(3):
  U=[mask(pure(rows[i],m)) for i in ids];assert all(rank1(x) for x in U)
  w=[[i for i,x in zip(ids,U,strict=True) if all(act(x,u) in V for u in V)] for V in subspaces]
  mx=max(map(len,w));H=[(sorted(s),u) for s,u in zip(subspaces,w,strict=True) if len(u)==mx]
  S.append((mx,H))
 print(name,'maximum preserved rank-one anchors per mode',[m for m,h in S],'defect',min(32-m for m,h in S),flush=True)
 ANS.append((name,ids,S))
(P/'strassen_nested_robust_cyclic_algebra_m0.json').write_text(json.dumps(ANS,separators=(',',':'))+'\n')
