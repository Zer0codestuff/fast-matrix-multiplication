#!/usr/bin/env python3
"""Exact footprint catalogue where the outer-weighted lower bound can be strictly smaller than physical rank."""
from pathlib import Path
from itertools import product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import sys,json
P=Path('.')
m=int(sys.argv[1]) if len(sys.argv)>1 else 0
d=int(sys.argv[2]) if len(sys.argv)>2 else 6
D=[list(map(int,l.split())) for l in (P/f'strassen_nested_quota3_minimal_rank2_rectangle_m{m}.in').read_text().splitlines()]
F=D[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
L=[list(map(int,l.split())) for l in (P/f'strassen_nested_quota2_gauge_line_join_m{m}.in').read_text().splitlines()[-6:]]
Fx=[t[2] for t in F]
def xor(T):
 z=0
 for a in T:z^=a
 return z
def bits(m):
 while m:
  b=m&-m;m^=b;yield b.bit_length()-1
def fx(M,x):return xor(M[j] for j in bits(x))
def plane(A):
 B={0}
 for a in A:B|={b^a for b in B}
 return sum(1<<b for b in B)
def size(x):return x.bit_count()
def rk(P):return size(P).bit_length()-1
def places(X):return sum(1<<x for x in X)
def kn(x,y):return xor(y<<(4*i) for i in bits(x))
def linear(p,q):
 B=[None]*4
 for x,y in zip(p,q,strict=True):
  while x:
   k=x.bit_length()-1
   if B[k] is None:B[k]=(x,y);break
   v,w=B[k];x^=v;y^=w
  if not x and y:return None
 if any(x is None for x in B) or rk(plane(y for x,y in B))!=4:return None
 D=[]
 for j in range(4):
  x=1<<j;y=0
  while x:
   v,w=B[x.bit_length()-1];x^=v;y^=w
  D.append(y)
 assert all(fx(D,x)==y for x,y in zip(p,q))
 return D
Ix={frozenset((a,b) for a,b,c in g):i for i,g in enumerate(G)}
assert len(Ix)==36
inmaps=[]
for R in L:
 A,B=R[:4],R[4:];Cc={0:0};perm=[]
 for g in G:
  V=[(fx(A,a),fx(B,b),c) for a,b,c in g]
  j=Ix[frozenset((a,b) for a,b,c in V)];perm.append(j)
  q={(a,b):c for a,b,c in G[j]}
  for a,b,c in V:
   t=q[a,b];assert c not in Cc or Cc[c]==t;Cc[c]=t
 assert set(Cc)==set(Cc.values())==set(range(16)) and len(set(perm))==36
 assert all(Cc[a^b]==Cc[a]^Cc[b] for a,b in product(range(16),repeat=2))
 inmaps.append([Cc[x] for x in range(16)])
outer=[]
for p in permutations(range(7)):
 maps=[linear([f[j] for f in F],[F[i][j] for i in p]) for j in range(3)]
 if all(maps):outer.append(p)
assert len(outer)==6,outer
byD=defaultdict(set);Gm=defaultdict(int)
for j,g in enumerate(G):
 C=[t[2] for t in g]
 assert len(set(C))==7
 for v in range(128):
  x=places(C[i] for i in bits(v));h=plane(bits(x));byD[rk(h)].add(x);Gm[x]|=1<<j
byD={d:sorted((s,plane(bits(s)),size(s)) for s in x) for d,x in byD.items()}
oc=[rk(plane(Fx[i] for i in bits(v))) for v in range(128)]
cap=[0,1,3,5,7]
imaps=[{x:places(M[j] for j in bits(x)) for x in Gm} for M in inmaps]
locmin={}
for x in Gm:
 if x in locmin:continue
 Q=[x];V={x}
 for p in Q:
  for M in imaps:
   z=M[p]
   if z not in V:V.add(z);Q.append(z)
 h=min(V)
 locmin.update((z,h) for z in V)

target=int(sys.argv[3]) if len(sys.argv)>3 else 10
bmin=int(sys.argv[4]) if len(sys.argv)>4 else 0
bmax=int(sys.argv[5]) if len(sys.argv)>5 else d
pre=f'strassen_nested_quota3_corrected_geometry_d{d}_s{target}_b{bmin}-{bmax}_m{m}'
R=[(*I,places((a,b,a^b))) for I in __import__('itertools').combinations(range(7),3) if not xor(Fx[j] for j in I) for a,b in __import__('itertools').combinations(range(1,16),2) if a^b>b]
P=[]
for e in product(range(5),repeat=7):
 n=sum(cap[x] for x in e)
 if n<target or any(tuple(e[j] for j in p)<e for p in outer):continue
 b=sum(oc[sum(1<<i for i,x in enumerate(e) if x>=t)] for t in range(1,5))
 if bmin<=b<=bmax:P.append((b,e))
with open(pre+'.in','w') as f:
 print(d,target,len(R),len(P),file=f);print(*Fx,file=f)
 for I in R:print(*I,file=f)
 for k in range(5):
  print(len(byD[k]),file=f)
  for s,h,n in byD[k]:print(s,int(locmin[s]==s),file=f)
 for b,e in P:print(b,*e,file=f)
with open(pre+'_sym.in','w') as f:
 print(len(outer),len(inmaps),file=f)
 for p in outer:print(*p,file=f)
 for p in inmaps:print(*p,file=f)
print('canonical marginal profiles',len(P),dict(Counter(b for b,e in P)))
