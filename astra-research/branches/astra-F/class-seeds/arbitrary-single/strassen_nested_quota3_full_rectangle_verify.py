"""Independent endpoint recheck: use literal 16x16 dyads and a lookup of the 128 outer matrices."""
from collections import defaultdict, Counter
from itertools import combinations, product
from pathlib import Path
P=Path('.')
D=[list(map(int,l.split())) for l in (P/'strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()]
F=D[:7]
G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
def dy(a,b,n):return sum(b<<(n*j) for j in range(n) if a>>j&1)
def xor(L):
 x=0
 for u in L:x^=u
 return x
def sub(P):
 S={0}
 for a in P:S|={x^a for x in S}
 return S
W=list(dy(a,b,4) for a,b,c in F)
V={xor(W[j] for j in range(7) if m>>j&1):m for m in range(128)}
assert len(V)==128
gcoord=[{xor(dy(a,b,4) for j,(a,b,c) in enumerate(q) if x>>j&1):x for x in range(128)} for q in G]
def blocks(Z):
 out=[0]*7
 for i,j in product(range(4),repeat=2):
  x=0
  for a in range(4):x|=((Z>>(16*(4*i+a)+4*j))&15)<<(4*a)
  m=V.get(x)
  if m is None:return None
  for l in range(7):
   if m>>l&1:out[l]|=1<<(4*i+j)
 return out
R=[list(map(int,l.split()[1:])) for l in (P/'strassen_nested_quota3_full_rectangle_rank2_affine_m0.txt').read_text().splitlines() if l.startswith('hard')]
L=defaultdict(lambda:defaultdict(set))
for i,u,a,b,c,d in (tuple(map(int,l.split())) for l in (P/'strassen_nested_quota3_full_rectangle_pair_endpoints_m0.txt').read_text().splitlines()):
 Q=blocks(dy(a,b,16)^dy(c,d,16));assert Q is not None
 j,k,l,a0,b0,c0,g,h,t,s,r,*X=R[i-1]
 E=(a0,b0,c0)
 v=0
 for n,(e,gau) in enumerate(zip((j,k,l),(g,h,t),strict=True)):
  q=gcoord[gau][Q[e]]
  for n2,pnt in enumerate(E):
   f=next(i for i,term in enumerate(G[gau]) if term[2]==pnt)
   v|=((q>>f)&1)<<(3*n+n2)
 assert v==u and u in X
 L[i][u].add(dy(a,b,16))
N=0;good=0
for i,P in L.items():
 for a,b,c,d in combinations(sorted(P),4):
  if len(sub((a^b,a^c,a^d)))!=8:continue
  for X in product(P[a],P[b],P[c],P[d]):
   N+=1;good+=blocks(xor(X)) is not None
assert len(R)==len(L)==12 and N==3888 and good==0,(len(L),N,good)
print('direct full-matrix endpoint sum tests:',N,'admitted in outer relaxed pairspace:',good)
