"""Finite exact obstruction for the rank-two occurrence equality (3,3,6) profile."""
from itertools import permutations, product
from pathlib import Path
from collections import Counter
import json
def basis(L):
 D={}
 for v in L:
  while v:
   p=v.bit_length()-1
   if p not in D:D[p]=v;break
   v^=D[p]
 return D
def rem(v,D):
 R=0
 while v:
  p=v.bit_length()-1
  if p in D:v^=D[p]
  else:R^=1<<p;v^=1<<p
 return R
def app(S,x):
 y=0
 for i in range(len(S)):
  if x>>i&1:y^=S[i]
 return y
def coords(r):
 q=r-3;P=[(a,b)for a,b in permutations(range(1,1<<q),2)if a!=b] if q==2 else [(1,)]
 H=[[1,2,4]+[(u<<3)|w for u,w in zip(a,b)]for a,b in product(P,product(range(8),repeat=q))]
 assert len(H)==(8 if r==4 else 384)
 T={x for x in permutations(range(1,1<<r),3)if len(basis(x))==3};N=len(T);Z=[]
 while T:
  x=min(T);S={tuple(app(p,u)for u in x)for p in H}
  assert S<=T;T-=S;Z.append((x,len(S)))
 assert sum(n for x,n in Z)==N
 return N,Z
def dy(a,b):return sum(b<<(5*i)for i in range(4)if a>>i&1)
def analyze():
 N,A=coords(4);M,B=coords(5)
 P0,D0=(1,2,4),(1,2,4)
 L0=[dy(a,b)for a,b in zip(P0,D0)]
 E0=basis(L0)
 cells=list(product(range(3),repeat=2))[:-1]
 S=Counter();raw=Counter();survivors=[]
 for (U,q),(V,r) in product(A,B):
  wt=q*r;S['charts']+=1;raw['charts']+=wt
  if any(P0[i]==U[j]or D0[i]==V[j]for i,j in cells):
   S['zero rank high']+=1;raw['zero rank high']+=wt;continue
  L1=[dy(a,b)for a,b in zip(U,V)]
  if len(basis(L0+L1))!=6:
   S['L0-L1 intersection']+=1;raw['L0-L1 intersection']+=wt;continue
  L2=[dy(P0[i]^U[j],D0[i]^V[j])for i,j in cells]
  k=len(basis(L2))
  if k>5:S['overcapacity L2']+=1;raw['overcapacity L2']+=wt;continue
  E=basis(L0+L1+L2)
  if len(E)!=6+k:S['non-direct sum']+=1;raw['non-direct sum']+=wt;continue
  Q=[rem(dy(P0[i],V[j]),E)for i,j in cells]
  assert Q==[rem(dy(U[j],D0[i]),E)for i,j in cells]
  if len(basis(Q))!=8:S['quotient rank <8']+=1;raw['quotient rank <8']+=wt;continue
  S['survives']+=1;raw['survives']+=wt
  survivors.append(dict(U=U,V=V,L2dim=k,L0=L0,L1=L1,L2=L2,quotient=Q))
 assert raw['charts']==N*M
 d=dict(raw_coordinate_chart_counts=raw,orbit_chart_counts=S,num_U=len(A),num_V=len(B),rawU=N,rawV=M,survivors=survivors)
 print(json.dumps({k:v for k,v in d.items()if k!='survivors'},indent=2),flush=True)
 Path('binary425-D413-equality-335-grid-independent-replay.json').write_text(json.dumps(d,indent=2)+'\n')
if __name__=='__main__':analyze()
