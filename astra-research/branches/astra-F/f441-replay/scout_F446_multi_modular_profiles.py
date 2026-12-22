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
dim=int(sys.argv[2])if len(sys.argv)>2 else 5
R={}
for n in (p.parent/'f440-replay'/'F440_three_u_samples.jsonl',p/'F441_four_samples.jsonl',p/'F444_six_samples.jsonl',p/'F448_six_extra_samples.jsonl'):
 if not n.exists():continue
 for z in map(json.loads,n.read_text().splitlines()):
  u=tuple(z['u'])
  if any(u[dim:]):continue
  if len(u)<dim:u+=(0,)*(dim-len(u))
  R[u[:dim]]=z
def simplex(s,d):
 if d==1:yield (s,);return
 for a in range(s+1):
  for z in simplex(s-a,d-1):yield (a,)+z
def grid(d):return [z for s in range(d+1)for z in simplex(s,dim)]
N=0
while all(u in R for u in grid(N+1)):N+=1
if len(sys.argv)>1:N=min(N,int(sys.argv[1]))
X=grid(N);n=len(X)
print('complete simplex',N,n,flush=True)
Groups=[]
for a in range(dim):
 H={}
 for j,x in enumerate(X):H.setdefault(x[:a]+x[a+1:],[]).append((x[a],j))
 J={}
 for z in H.values():
  z.sort();assert [t for t,_ in z]==list(range(len(z)))
  J.setdefault(len(z),[]).append([j for _,j in z])
 Groups.append({k:np.asarray(v,dtype=np.int64)for k,v in J.items()})
L={l:np.asarray([[(-1)**(a-b)*comb(a,b)if b<=a else 0 for b in range(l)]for a in range(l)],dtype=np.float64)for l in range(1,N+2)}
def differences(Y):
 Y=Y.astype(np.float64)
 for J in Groups:
  for k,inds in J.items():
   if k==1:continue
   Y[inds]=np.rint(L[k]@Y[inds])%P
 return Y.astype(np.int64)
C=grid(min(6,N));W=np.array([[prod(pow(u,t,P)for u,t in zip(x,h))%P for h in C]for x in X],dtype=np.int64)
ys=np.array([[[[Q(v).numerator*pow(Q(v).denominator,-1,P)%P for v in m]for m in s]for s in R[x]['slots']]for x in X],dtype=np.int64)
prior=None
if 'F446_PRIOR' in os.environ:prior=json.loads(Path(os.environ['F446_PRIOR']).read_text())['factors']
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
  cand=prior[j][a]if prior is not None else None
  if a==2 and cand is None and prior is not None:
   E.append(None);summ[None]+=1;print(j,a,None,flush=True);continue
  C0=[int(k)for k in np.flatnonzero(np.any(ys[:,j,a],axis=0))]
  if not C0:raise Exception('all-zero factor')
  MW=[differences((ys[:,j,a,k,None]*W)%P) for k in C0]
  got=None
  # Try the lower-degree census profile first before scanning the wider chart.
  pairs=[(d,e)for d in range(min(6,N)+1)for e in range(N)]
  if cand is not None:
   guess=tuple(cand[:2]);pairs=[guess]+[x for x in pairs if x!=guess]
  for d,e in pairs:
   ms=len(grid(d));h=len(grid(e))
   A=np.concatenate([m[h:,:ms] for m in MW],axis=0)
   if A.shape[0]<ms+10:continue
   q,J=null(A)
   if q is None:continue
   vals=W[:,:ms]@q%P
   if not np.all(vals):continue
   got=(d,e,q.tolist(),C0,J)
   break
  print(j,a,None if got is None else got[:2],flush=True)
  E.append(got)
  summ[None if got is None else got[:2]]+=1
 Dg.append(E)
print('hist',summ,flush=True)
(p/f"scout_F446_modular_profiles_d{dim}_{P}.json").write_text(json.dumps(dict(p=P,N=N,factors=Dg),separators=(',',':'))+'\n')
