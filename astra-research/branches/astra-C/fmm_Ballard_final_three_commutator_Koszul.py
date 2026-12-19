"""Compound Koszul flattening of the normalized commutator 2-form."""
from pathlib import Path
src=Path('fmm_Ballard_nine_locus_cover.py').read_text();src=src[src.index('from pathlib'):src.index('def attempt(')].replace("P.add_argument('--out',required=True);P.add_argument('--only',default='*');a=P.parse_args()","")
exec(src)
from random import Random
from itertools import combinations
import numpy as np
rng=Random(382)
S=load('C-FMM-376-Ballard-nine-verified-coverage.json')['case_ids']
p=65521
def rank(Q,inv=False):
 D=np.array(Q,dtype=np.int64)%p
 n,m=D.shape;u=0
 if inv:
    assert n==m;D=np.hstack((D,np.eye(n,dtype=np.int64)))
 for j in range(m):
    q=np.flatnonzero(D[u:,j])
    if not len(q):continue
    i=u+q[0]
    D[[u,i],:]=D[[i,u],:]
    D[u,:]=D[u,:]*pow(int(D[u,j]),-1,p)%p
    if inv:
       k=D[:,j].copy();k[u]=0
       D=(D-k[:,None]*D[u,None,:])%p
    else:D[u+1:]=(D[u+1:]-D[u+1:,j,None]*D[u,None,:])%p
    u+=1
    if u==n:break
 return D[:,n:] if inv and u==n else (None if inv else u)
def comp(D):
    k=D[0].shape[0];d=len(D);R=list(combinations(range(d),3))
    F=np.zeros((len(R)*k,d*k),dtype=np.int64)
    for i,j in combinations(range(d),2):
      C=(D[i]@D[j]-D[j]@D[i])%p
      for z in range(d):
          if z in (i,j):continue
          Q=tuple(sorted((i,j,z)));r=R.index(Q)
          F[r*k:(r+1)*k,z*k:(z+1)*k]=(-1)**(int(i>z)+int(j>z))*C
    return F
O=[]
for ix,ids in S.items():
 high=None
 for m in range(3):
    A,B,C1=make_terms(ids,m,None)
    if A.rows<5:continue
    for k in sorted([q for q in (5,6) if q<=min(B.rows,C1.rows)],reverse=True):
       cert=None;mx=0
       for test in range(170):
          H=np.eye(B.rows,dtype=np.int64)[:k,:] if test==0 else np.asarray([[rng.randrange(-2,3) for _ in range(B.rows)] for _ in range(k)])
          K=np.eye(C1.rows,dtype=np.int64)[:k,:] if test==0 else np.asarray([[rng.randrange(-2,3) for _ in range(C1.rows)] for _ in range(k)])
          J=np.eye(A.rows,dtype=np.int64)[:5,:] if test==0 else np.asarray([[rng.randrange(-2,3) for _ in range(A.rows)] for _ in range(5)])
          M=[(H@np.asarray(B.tolist())@np.diag(v)@np.asarray(C1.tolist()).T@K.T).astype(np.int64)
             for v in J@np.asarray(A.tolist(),dtype=np.int64)]
          inv=rank(M[0],True)
          if inv is None:continue
          D=[(X@inv)%p for X in M[1:]]
          G=comp(D);q=rank(G);mx=max(mx,q)
          if q>6*(8-k):
             cert=dict(case=int(ix),ids=ids,mode=m,dim=k,test=test,X=H.tolist(),Y=K.tolist(),first=J.tolist(),rank_mod=q,bound=6*(8-k),prime=p)
             print('FOUND',cert,flush=True);O.append(cert);break
       print(ix,m,k,'max',mx,'threshold',6*(8-k),flush=True)
       if cert:break
    if cert:break
 Path('C-FMM-382-Ballard-final-three-Koszul-commutator.json').write_text(json.dumps(O,indent=2))
