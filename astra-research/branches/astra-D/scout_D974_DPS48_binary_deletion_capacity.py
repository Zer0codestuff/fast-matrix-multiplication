#!/usr/bin/env python3
"""Binary quotient-by-one-direction capacity tests, one per exact symmetry orbit."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import combinations
from flint import nmod_mat
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
import scipy.sparse as sp

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def R(A):return np.array(A.tolist(),np.int64)
def main():
 P=json.loads(Path('scout-D964-DPS48-binary-orbit-search-input.json').read_bytes())
 T=np.zeros((8,8,8),np.int64)
 for i,j,k in P['binary_target']:T[i,j,k]=1
 Q=np.array([[h>>a&1 for a in range(8)]for h in range(256)],np.int64)
 L=[A[0]for p,A in P['actions']if p[0]==0]
 Z=set(range(1,256));sizes=[]
 while Z:
  x=min(Z);O={h[x]for h in L};Z-=O
  sizes.append((x,len(O)))
 print('orbit reps',sizes,flush=True)
 O=[]
 for x,l in sizes:
  U,k=nm(Q[x].reshape(1,8)).nullspace();assert k==7
  B=R(U)[:,:7].T.copy()
  assert not np.any(B@Q[x]%2)
  M=np.einsum('ai,ijk->ajk',B,T)%2
  rows=[]
  for a in range(3):
   V=M.swapaxes(0,a).copy();n,d,e=V.shape
   Q0=np.array([[h>>a&1 for a in range(n)]for h in range(1<<n)],np.int64)
   B0=(Q0@V.reshape(n,-1)%2).reshape(-1,d,e)
   H=[nm(A).rank()for A in B0]
   Y=Q0@Q0[1:].T%2
   pieces=[([i],int(H[i]),Y[i].astype(bool))for i in range(1,1<<n)]
   for i,j in combinations(range(1,1<<n),2):
    k=i^j
    if k<j:continue
    rhs=(H[i]+H[j]+H[k]+1)//2
    pieces.append(([i,j,k],rhs,(Y[i]|Y[j]).astype(bool)))
   D=np.stack([m[2]for m in pieces]);C=np.array([m[1]for m in pieces])
   V0=linprog(np.ones(len(Q0)-1),A_ub=sp.csr_matrix(-D.astype(np.int64)),b_ub=-C,bounds=(0,None),method='highs')
   lam=[Fraction(str(-v)).limit_denominator(10**6)for v in V0.ineqlin.marginals]
   den=lcm(*(q.denominator for q in lam));L0=np.array([int(v*den)for v in lam],dtype=object)
   den=max(den,int(max(D.T@L0)));val=Fraction(int(C@L0),den)
   print('delete',x,'orbit',l,'axis',a,'lower',val,'active',np.count_nonzero(L0),flush=True)
   rows.append(dict(mode=a,result=str(val),den=den,dual=[dict(slices=pieces[k][0],weight=int(L0[k]),required=int(C[k]))for k in np.flatnonzero(L0)]))
  O.append(dict(deleted=x,orbit_length=l,quotient_matrix=B.tolist(),dual_results=rows))
 st=json.dumps(O,indent=2)+'\n';f=Path('scout-D974-DPS48-binary-deletion-capacity.json');f.write_text(st);print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
