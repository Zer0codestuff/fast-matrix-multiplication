"""Measure full (not just duplicated-pair) term-image quotients."""
from pathlib import Path
from itertools import combinations
from random import Random
from flint import nmod_mat
import sys,json
from scout_E35_crown_other_koszul_projections import build
def grow(l,p,q):
 P=65521;n=2*l;B=list(combinations(range(q),(q-1)//2));C=list(combinations(range(q),(q+1)//2));J={v:i for i,v in enumerate(C)}
 Q=[]
 for groups in ([],[[0,1]],[[0,1],[2,3]],[[0,1],[2,3],[4,5]]):
  if groups and groups[-1][-1]>=l:continue
  G,H,X=build(l,129085,groups,q)
  F=[[a+p*b for a,b in zip(u,v)]for u,v in zip(G,H)]
  M=nmod_mat(F,P);r=M.rank()
  # kernel in physical row-coordinates
  L,s=M.transpose().nullspace();L=L.transpose().tolist()[:s]
  def delta(k,abc):
   z=[0]*n
   for i,x,y in abc:z[i]=x;z[l+i]=y
   if not p:
    # add a constant across one colour to impose the concise condition
    v=pow(l,-1,P)*(sum(z[:l])-sum(z[l:]))%P
    for i in range(l,n):z[i]+=v
   for i in range(l):z[i]+=k;z[l+i]+=k
   Z=[sum(x*y for x,y in zip(row,z))%P for row in X]
   N=[[0]*len(B)for _ in range(n*len(C))]
   for j,T in enumerate(B):
    for a in range(q):
     if a in T:continue
     Y=tuple(sorted((a,*T)));s0=(-1)**Y.index(a)*Z[a]
     N0=J[Y]*n
     for i,b in enumerate(z):N[N0+i][j]=(s0*b)%P
   NN=nmod_mat(N,P);V=[[0]*(len(B)*n)for t in range(len(B))]
   for j in range(len(B)):
    for i,v in enumerate(z):V[j][j*n+i]=v%P
   C0=NN*nmod_mat(V,P)
   return [(M-C0*v).rank()for v in (1,)]
  R=[('mean+equal',[]),('local-A',[(0,1,0)]),('local-mixed',[(0,1,2)]),('diag-two',[(0,1,1),(2,1,1)]),('anti-two',[(0,1,-1),(2,-1,1)]),('two-A',[(0,1,0),(2,1,0)]),('two-diff',[(0,1,0),(2,0,1)]),('three',[ (k,k+4,k*k+3) for k in (0,2,4)]),('many',[(k,k,k*k)for k in range(l)])]
  Z=[[name,[delta(k,Q0)for k in (0,1,)]]for name,Q0 in R]
  print(l,p,groups,r,Z,flush=True)
  Q.append(dict(groups=groups,rank=r,slacks=Z))
 return Q
if __name__=='__main__':
 O={key:grow(*map(int,key.split(',')))for key in sys.argv[1:]}
 Path('B-E35-CROWN-TERM-SLACK-HIGHER-DELETION-SCOUT.json').write_text(json.dumps(O,indent=2)+'\n')
