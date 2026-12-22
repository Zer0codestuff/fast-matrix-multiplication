#!/usr/bin/env python3
from pathlib import Path
import numpy as np,json
from itertools import combinations
from scout_D886_DPS48_splice_palettes import T,mod,arr,C,chart,p

def chartW(t):
 X=T.copy();Z=np.zeros((48,32),np.int64)
 J=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
 for h,q in enumerate([t,t*t*pow(t+1,-1,p)%p]):
  for j,v in J[h]['entries']:Z.reshape(-1)[j]+=q*v
 X[:,0]=(X[:,0]+Z[:,:16].reshape(48,4,4))%p
 X[:,1]=(X[:,1]+Z[:,16:].reshape(48,4,4)*pow(4,-1,p))%p
 return X

def combine(X):
 H=T.copy()
 for a in range(3):
  for i,M in enumerate(T[:,a]):
   r=1+(i>=32)
   ii=next(list(h)for h in combinations(range(4),r)if mod(M[list(h)]).rank()==r)
   R=M[ii]; jj=next(list(h)for h in combinations(range(4),r)if mod(R[:,list(h)]).rank()==r)
   Ri=arr(mod(R[:,jj]).inv());L=M[:,jj]@Ri%p
   Li=arr(mod(L[ii]).inv())
   A,B=X[a][i,a],X[(a+1)%3][i,a]
   AA=A[:,jj]@Ri%p;BB=Li@B[ii]%p
   if not np.all(AA@R%p==A):return ('L',i,a)
   if not np.all(L@BB%p==B):return ('R',i,a)
   H[i,a]=AA@BB%p
 return H

if __name__=='__main__':
 E=np.einsum('ti,tj,tk->ijk',*T.reshape(48,3,16).transpose(1,0,2))%p
 for x,y,z in [((5,7),(9,17),2),((9,17),(5,7),7),((5,7),(5,7),11),((0,0),(0,0),2),((5,7),(0,0),2),((0,0),(5,7),2)]:
  K=combine([chart(C[1],*x),chartW(z),chart(C[0],*y)])
  if isinstance(K,tuple):print(x,y,z,'factor fail',K);continue
  S=np.einsum('ti,tj,tk->ijk',*K.reshape(48,3,16).transpose(1,0,2))%p
  print(x,y,z,np.count_nonzero(E!=S))
