#!/usr/bin/env python3
"""Certified optimal-face projections for all rank-eight slices on 7×8×8 quotients."""
from pathlib import Path
import numpy as np,json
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
 E=json.loads(Path('scout-D974-DPS48-binary-deletion-Aonly.json').read_bytes())
 T=np.zeros((8,8,8),np.int64)
 for i,j,k in P['binary_target']:T[i,j,k]=1
 Q=np.array([[h>>a&1 for a in range(7)]for h in range(128)],np.int64)
 W=Q@Q[1:].T%2
 out=[]
 for U in E:
  y=U['deleted']
  if U['dual_results'][0]['result']!='14':continue
  C=np.array(U['quotient_matrix'],np.int64)
  K=np.einsum('ai,ijk->ajk',C,T)%2
  N=np.einsum('ai,ijk->ajk',Q,K)%2
  H=[nm(A).rank()for A in N]
  P0=[((i,),H[i],W[i])for i in range(1,128)]
  P0 += [((i,j,i^j),(H[i]+H[j]+H[i^j]+1)//2,W[i]|W[j])for i,j in combinations(range(1,128),2)if(i^j)>j]
  M=np.stack([r for s,n,r in P0]);k=np.array([n for s,n,r in P0],np.int64);A=sp.csr_matrix(-M)
  def solve(c,bar):
   a=linprog(-c,A_ub=A,b_ub=-k,A_eq=np.ones((1,127)),b_eq=[14],bounds=(0,None),method='highs')
   if a.status or a.fun<=-bar+1e-8:return None
   u=[Fraction(str(-v)).limit_denominator(10000)for v in a.ineqlin.marginals]
   v=Fraction(str(a.eqlin.marginals[0])).limit_denominator(10000)
   den=lcm(v.denominator,*(x.denominator for x in u))
   l=np.array([int(x*den)for x in u],dtype=object)
   assert min(l)>=0
   p=min(int(v*den),-int(max(M.T@l+c.astype(object)*den)))
   assert max(M.T@l+c.astype(object)*den+p)<=0
   value=Fraction(-int(k@l)-14*p,den)
   if value>=bar:return None
   return dict(bound=str(value),den=den,eq_coefficient=p,nonzero=[dict(functionals=P0[i][0],weight=int(l[i]),rhs=int(k[i]))for i in np.flatnonzero(l)])
  tight=[];excluded=[]
  for x in range(1,128):
   if H[x]!=8:continue
   v=solve(W[x],9)
   if v is not None:tight.append(dict(functional=x,**v))
  print('deleted',y,'tight rank8',len(tight),'of',H.count(8),flush=True)
  for a in range(127):
   c=np.zeros(127,np.int64);c[a]=1
   v=solve(c,1)
   if v is not None:excluded.append(dict(mask=a+1,**v))
  print('deleted',y,'allowed',127-len(excluded),flush=True)
  out.append(dict(deleted=y,tight=tight,excluded=excluded))
  Path('scout-D977-DPS48-binary-deletion-full-face.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
