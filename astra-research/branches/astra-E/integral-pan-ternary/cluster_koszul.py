#!/usr/bin/env python3
from triple_scan import T,A
from triple_koszul import reduce
from itertools import combinations, permutations,product
from sys import argv
from math import comb
import json
P=101
C={
 'pair':[(0,1,2),(0,1,3)],
 'book':[(0,1,2),(0,1,3),(0,1,4)],
 'chain':[(0,1,2),(0,1,3),(0,3,4)],
 'tri_star':[(0,1,2),(0,1,3),(0,2,3)],
 'tetra':list(combinations(range(4),3)),
}
def assemble(tri,sign):
 d=1+max(max(t)for t in tri)
 L=list(permutations(range(d),2))
 index={(p,q,i,j):k for k,(p,q,(i,j))in enumerate(product(range(2),range(2),L))}
 T0=[]
 for t,s in zip(tri,sign):
  M=[index[p,q,t[i],t[j]]for p,q,(i,j)in product(range(2),range(2),A)]
  for f in T:
   T0.append([{M[k]:v*(s if a==0 else 1)for k,v in enumerate(f[a])if v}for a in range(3)])
 return T0,len(index)
def koszul(Q,basis,p,j):
 d=len(basis[0]);l=len(basis[1]);r=len(basis[2])
 J=[{v:k for k,v in enumerate(L)}for L in basis]
 T=[[{J[a][i]:v for i,v in z.items()if i in J[a]}for a,z in enumerate(t)]for t in Q]
 left=list(combinations(range(d),j));right={a:i for i,a in enumerate(combinations(range(d),j+1))}
 V=[{} for _ in range(len(left)*l)]
 for u,v,w in T:
  for i,I in enumerate(left):
   X=[(right[tuple(sorted((*I,k)))]*r,((-1)**sum(t<k for t in I))*u[k])
      for k in u if k not in I]
   for a,va in v.items():
    M=V[i*l+a]
    for k,s in X:
     for b,wb in w.items():M[k+b]=M.get(k+b,0)+s*va*wb
 return len(reduce(V,len(right)*r,p))
def main():
 kind,j=argv[1],int(argv[2])
 tri=C[kind]
 for ss in product((1,-1),repeat=len(tri)-1):
  Q,n=assemble(tri,(1,*ss))
  J=[reduce([t[a]for t in Q],n,P)for a in range(3)]
  r=koszul(Q,J,P,j);s=comb(len(J[0])-1,j)
  print(json.dumps(dict(kind=kind,relative_signs=ss,j=j,dimensions=list(map(len,J)),rank=r,atom_rank=s,
                        lower=(r+s-1)//s,upper=len(Q))),flush=True)
if __name__=='__main__':main()
