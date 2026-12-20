"""Independent replay: verify exact rank-one projections, then C705 leaf certificates."""
from pathlib import Path
from itertools import combinations
from math import comb
import argparse,json,numpy as np
from flint import fmpq_mat,nmod_mat
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('inputs',nargs='+');a=P.parse_args();M=65521
Z=np.loadtxt('C-FMM-223-Ballard-matroid-seed.txt',dtype='int64');p=Z[:,0];Z=Z[:,1:];A0=[Z,Z[p[p]],Z[p]]
H=Path('fmm_Ballard_eleven_joint_certificate_audit.py').read_text();exec(H[H.index('def flat('):H.index('\nreport={}')])

def matroid_restrict(T):
 for m in range(3):
  S=np.moveaxis(T,m,0);d=len(S);B=S.reshape(d,-1).T;Q0=nmod_mat(B.shape[0],B.shape[1],(B.ravel()%M).tolist(),M);R,r=Q0.rref();J=[]
  for i in range(r):J.append(next(j for j in range(d) if R[i,j]));
  T=np.take(T,J,axis=m)
 return T
report={}
for f in a.inputs:
 for w in json.loads(Path(f).read_text()):
  C=w['certificate']
  if not C:continue
  ids=w['ids'];T=np.einsum('ia,ib,ic->abc',*(U[ids] for U in A0));k=0
  for s in C['path']:
   T=matroid_restrict(T);assert tuple(s['shape'])==T.shape
   m=s['contract'];ax=s['kill'];assert m!=ax
   S=np.moveaxis(T,m,0);B=np.tensordot(np.array(s['covector'],dtype='int64'),S,axes=(0,0));assert Q(B).rank()==1
   i,j=np.argwhere(B)[0];u=B[:,j] if ax==min(k for k in range(3) if k!=m) else B[i,:]
   v=s['vector'];assert Q(np.stack([u,v])).rank()==1 and any(v)
   T=prim(cut(T,ax,v));k+=1
  T=matroid_restrict(T);assert tuple(C['tensor_shape'])==T.shape
  last=test(T,C['test']);assert k+C['test']['bound']==11
  report.setdefault(str(w['mask']),[]).append(dict(source=f,drops=k,leaf=last));print(w['mask'],k,last,flush=True)
Path(a.out).write_text(json.dumps(report,indent=2))
