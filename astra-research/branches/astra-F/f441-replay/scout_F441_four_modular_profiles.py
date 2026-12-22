"""Finite-difference multivariate rational reconstruction profile scout."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import comb,prod
from collections import Counter
import os,json,sys
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['VECLIB_MAXIMUM_THREADS']='1'
import numpy as np
p=Path(__file__).parent
P=int(os.environ.get("F441_PRIME","1000003"))
B0={tuple(z['u'])+(0,):z for z in map(json.loads,(p.parent/'f440-replay'/'F440_three_u_samples.jsonl').read_text().splitlines())}
R=B0|{tuple(z['u']):z for z in map(json.loads,(p/'F441_four_samples.jsonl').read_text().splitlines())}
def grid(d):
 return [(a,b,c,s-a-b-c)for s in range(d+1)for a in range(s+1)for b in range(s-a+1)for c in range(s-a-b+1)]
N=0
while all(u in R for u in grid(N+1)):N+=1
if len(sys.argv)>1:N=min(N,int(sys.argv[1]))
X=grid(N);n=len(X)
print('complete simplex',N,n,flush=True)
B=np.array([[(-1)**(sum(a)-sum(b))*prod(comb(x,y)for x,y in zip(a,b))if all(y<=x for x,y in zip(a,b))else 0 for b in X]for a in X],dtype=np.float64)
C=grid(min(6,N));W=np.array([[prod(pow(u,t,P)for u,t in zip(x,h))%P for h in C]for x in X],dtype=np.int64)
ys=np.array([[[[Q(v).numerator*pow(Q(v).denominator,-1,P)%P for v in m]for m in s]for s in R[x]['slots']]for x in X],dtype=np.int64)
Dg=[]
summ=Counter()
def null(A):
 E={}
 for u in A:
  n=u.shape[0]
  q=u.copy()
  for k in sorted(E):
   a=int(q[k])
   if a:q=(q-a*E[k])%P
  nz=np.flatnonzero(q)
  if len(nz):
   k=int(nz[0]);E[k]=(q*pow(int(q[k]),-1,P))%P
   if len(E)==n:return None,None
 n=A.shape[1];q=np.zeros(n,dtype=np.int64)
 h=next(j for j in range(n)if j not in E)
 q[h]=1
 for k in sorted(E,reverse=True):q[k]=-int(np.dot(E[k],q))%P
 return q,tuple(sorted(E))
for j in range(17):
 E=[]
 for a in range(3):
  C0=[int(k)for k in np.flatnonzero(np.any(ys[:,j,a],axis=0))]
  if not C0:raise Exception('all-zero factor')
  MW=[np.rint(B@((ys[:,j,a,k,None]*W)%P).astype(np.float64)).astype(np.int64)%P for k in C0]
  got=None
  for d in range(min(6,N)+1):
   ms=len(grid(d))
   for e in range(N):
    h=len(grid(e))
    A=np.concatenate([m[h:,:ms] for m in MW],axis=0)
    if A.shape[0]<ms+10:continue
    q,J=null(A)
    if q is None:continue
    vals=W[:,:ms]@q%P
    if not np.all(vals):continue
    got=(d,e,q.tolist(),C0,J)
    break
   if got is not None:break
  print(j,a,None if got is None else got[:2],flush=True)
  E.append(got)
  summ[None if got is None else got[:2]]+=1
 Dg.append(E)
print('hist',summ,flush=True)
(p/f"scout_F441_four_modular_profiles_{P}.json").write_text(json.dumps(dict(p=P,N=N,factors=Dg),separators=(',',':'))+'\n')
