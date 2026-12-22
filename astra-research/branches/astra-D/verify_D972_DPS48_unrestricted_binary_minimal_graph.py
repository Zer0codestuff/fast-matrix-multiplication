#!/usr/bin/env python3
"""Rank-tight residual: exact 1312 term dictionary and crosswise inverse constraints."""
from pathlib import Path
import numpy as np,json,hashlib,time
from itertools import product
from flint import nmod_mat
from z3 import Solver,Bool,Not,Or,And,Xor, PbEq,sat
def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def ar(A):return np.array(A.tolist(),np.int64)
def main(av):
 D=json.loads(Path('verify-D971-DPS48-unrestricted-tight-inverse-filter.json').read_bytes())
 P=json.loads(Path('scout-D964-DPS48-binary-orbit-search-input.json').read_bytes())
 K=np.zeros((8,8,8),np.int64)
 for i,j,k in P['binary_target']:K[i,j,k]=1
 Q=np.array([[h>>a&1 for a in range(8)]for h in range(256)],np.int64)
 B=np.array(D['after_local_inverse_pairing'],np.int64);N=len(B)
 V=Q[B];X=np.ones((N,N),np.bool_)
 masks=[]
 for a,per in enumerate([(0,1,2),(1,0,2),(2,1,0)]):
  M=K.transpose(*per).copy()
  S,C,R=[V[:,k]for k in per]
  for x in D['tight_rank8_functionals'][a]:
   Z=np.einsum('i,ijk->jk',Q[x],M)%2
   Inv=ar(nm(Z).inv());j=np.flatnonzero(S@Q[x]%2)
   M0=R[j]@Inv@C[j].T%2
   assert np.all(np.diag(M0)==1)
   ok=(M0+M0.T)!=0   # Boolean OR after integer sum, not mod2.
   X[np.ix_(j,j)]&=~ok
   masks.append(j)
 np.fill_diagonal(X,False)
 print('max degree',max(X.sum(axis=0)), 'degree histogram',np.unique(X.sum(axis=0),return_counts=True),flush=True)
 n_edges=int(np.count_nonzero(X))//2
 print('dictionary',N,'compatible_edges',n_edges,'out of',N*(N-1)//2,flush=True)
 f=Path('verify-D972-DPS48-unrestricted-clique-graph.txt')
 with f.open('w')as F:
  print(N,n_edges,file=F)
  for i,j in zip(*np.where(np.triu(X,k=1))):print(int(i),int(j),file=F)
 L=[Bool('x'+str(i))for i in range(N)]
 S=Solver();S.set(timeout=av.timeout*1000)
 S.add(PbEq([(b,1)for b in L],14))
 for i,j in zip(*np.where(np.triu(~X,k=1))):
  S.add(Or(Not(L[int(i)]),Not(L[int(j)])))
 for j in masks:S.add(PbEq([(L[int(i)],1)for i in j],8))
 if av.parity:
  def xx(W):
   if len(W)==1:return W[0]
   if len(W)==2:return Xor(*W)
   m=len(W)//2
   return Xor(xx(W[:m]),xx(W[m:]))
  for i,j,k in product(range(8),repeat=3):
   J0=V[:,0,i]*V[:,1,j]*V[:,2,k]
   A=[L[int(q)]for q in np.flatnonzero(J0)]
   if not A:assert not K[i,j,k];continue
   S.add(xx(A) if K[i,j,k] else Not(xx(A)))
 print('Z3 starts',av.parity,'timeout',av.timeout,flush=True)
 t=time.time();result=S.check();print('status',result,'seconds',time.time()-t,flush=True)
 O=dict(status=str(result),requires_binary_Brent=av.parity,candidates=N,compatible_edges=n_edges)
 if result==sat:
  M=S.model();ix=[i for i in range(N)if bool(M.evaluate(L[i]))];assert len(ix)==14
  A=B[ix];W=np.einsum('ti,tj,tk->ijk',*V[ix].transpose(1,0,2))%2
  e=int(np.count_nonzero(W!=K))
  if av.parity:assert e==0
  O.update(selected_index=ix,selected_atoms=A.tolist(),binary_brent_discrepancies=e)
 print('result',O,flush=True)
 f=Path('verify-D972-DPS48-unrestricted-tight-sat-'+str(int(av.parity))+'.json')
 s=json.dumps(O,indent=2)+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':
    import argparse
    P=argparse.ArgumentParser()
    P.add_argument('--parity',action='store_true');P.add_argument('--timeout',type=int,default=120)
    main(P.parse_args())
