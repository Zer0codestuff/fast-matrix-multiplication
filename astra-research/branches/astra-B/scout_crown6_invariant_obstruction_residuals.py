"""Check whether nonnegative locality obstructions lie in modular row span."""
from pathlib import Path
from itertools import combinations
import numpy as np
from flint import nmod_mat
import sys,json,time
from scout_crown6_invariant_deletion_square_macaulay import mon,codes,canon,orb,d1,d2,d4,d8,I11,I22,I44,mul,p,n,R83

def go(fn):
 T=json.loads(Path(fn).read_bytes());R=np.array(T['coefficient_rows'],dtype=np.int64)
 assert list(map(int,orb))==T['orbit_codes']
 e=np.eye(n,dtype=np.int64)[:,::-1]
 E={}
 for i,j in combinations(range(6),2):
  a,b=(e[2*i]-e[2*j])%p,(e[2*i+1]-e[2*j+1])%p
  E[i,j]=(mul(a,a,I11,len(d2))+mul(b,b,I11,len(d2)))%p
 U=sum(E.values())%p
 S=sum((mul(a,b,I22,len(d4))for (i,a),(j,b)in combinations(E.items(),2)if len(set(i+j))==4),np.zeros(len(d4),dtype=np.int64))%p
 U2=mul(U,U,I22,len(d4));B0=[('S^3',S,S,S),('S^2 U^2',S,S,U2),('S U^4',S,U2,U2)]
 check=[]; V=[]
 for label,A,B,C in B0:
  R0=np.zeros(len(orb),dtype=np.int64)
  z=mul(A,B,I44,len(d8))
  for j in np.flatnonzero(C):
   if j not in R83:R83[j]=np.searchsorted(orb,canon(d8+d4[j])).astype(np.int32)
   R0=(R0+C[j]*np.bincount(R83[j],weights=z,minlength=len(orb)).astype(np.int64))%p
  X=R0.copy()
  for row in R:
   i=np.flatnonzero(row)[0];X=(X-X[i]*row)%p
  K=dict(target=label,residual_support=int(np.count_nonzero(X)),belongs=not np.any(X));check.append(K);V.append(X.tolist());print(K,flush=True)
 print('residual rank',nmod_mat(V,p).rank(),flush=True);Path(f'B-E35-CROWN6-INVARIANT-DELETION-v3-TARGET-RESIDUALS-p{p}.json').write_text(json.dumps(V)+'\n');Path('B-E35-CROWN6-INVARIANT-DELETION-v3-TARGETS.json').write_text(json.dumps(check,indent=2)+'\n')
if __name__=='__main__':go(sys.argv[1])
