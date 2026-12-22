#!/usr/bin/env python3
"""Find useful transverse rational parameters from the exact profile jet."""
from pathlib import Path
from flint import fmpq,fmpq_poly
import numpy as np,hashlib,json
from itertools import product,combinations
from verify_D901_DPS48_core_rational_uniformization import compose,reversion,fit
from collections import Counter

def recip(A,N):
 assert A[0]
 B=[1/A[0]]
 for i in range(1,N):B.append(-sum(A[j]*B[i-j]for j in range(1,i+1))/A[0])
 return fmpq_poly(B)
def main():
 P=Path('verify-D916-DPS48-third-character-jets.json')
 z=json.loads(P.read_bytes());N=len(z['jets']);C=[[fmpq(0)]*N for _ in range(2304)]
 for n,d,L in z['jets']:
  for j,v in L:C[j][n]=fmpq(v,d)
 F=np.empty(2304,dtype=object)
 for j,w in enumerate(C):F[j]=fmpq_poly(w)
 A=F.reshape(48,3,4,4)
 def ray(X):
  k=next(i for i in range(4)if any(v[0]for v in X[:,i]))
  Q=X[:,k];u=next(v[0]for v in Q if v[0]);return tuple(str(v[0]/u)for v in Q),Q
 def palette(a):
  L={};R={}
  for i in range(32):
   s,x=ray(A[i,a]);L.setdefault(s,(i,x))
   s,x=ray(A[i,(a-1)%3].T);R.setdefault(s,(i,x))
  assert len(L)==len(R)==8
  return list(L.values()),list(R.values())
 V=[]
 for a in range(3):
  L,R=palette(a)
  M=[[sum(u*v for u,v in zip(x,y)).truncate(N)for j,y in R]for i,x in L]
  t=set();Q=[]
  for i,j in combinations(range(8),2):
   for k,l in combinations(range(8),2):
    b=[M[i][k],M[j][l],M[i][l],M[j][k]]
    if any(not v[0]for v in b):continue
    U=(b[0]*b[1]*recip(b[2]*b[3],N)).truncate(N)
    q=U/U[0]-1
    if not q[1]:continue
    h=tuple(q.coeffs())
    if h in t:continue
    t.add(h);Q.append([a,[L[i][0],L[j][0]],[R[k][0],R[l][0]],q]);V.append(Q[-1])
  print('vertex',a,'unique linear-active cross ratios',len(Q),flush=True)
 g=Path('scout-D915-DPS48-third-character-slice.json')
 orb=json.loads(g.read_bytes())['orbits'];M=[48*i+16*a+k for O in orb for i,a in [O[0]]for k in range(16)]
 V=sorted(V,key=lambda z:(sum(len(str(c))for c in z[3]),[str(c)for c in z[3].coeffs()]))
 for h in V:
  rr=reversion(h[3],N)
  A0=[compose(F[i],rr,N).coeffs()for i in M];X=[a+[fmpq(0)]*(N-len(a))for a in A0]
  fits=[]
  for m in range(16):
   for d in range(m+1):
    e=m-d
    if max(d,e)>=N-2:continue
    q=fit(X,d,e)
    if q is None:continue
    print('candidate',h[:3],d,e,q[0],flush=True);fits.append(q);break
   if fits:break
  if fits:
   qa=dict(palette_parameter=h[:3],T=[str(x)for x in h[3].coeffs()],O=list(map(str,rr.coeffs())),
           rep_indices=M,representative_num=[[str(v)for v in Q.coeffs()]for Q in fits[0][1]],den=list(map(str,fits[0][0].coeffs())))
   st=json.dumps(qa,indent=2)+'\n';Path('scout-D918-DPS48-third-character-palette-fit.json').write_text(st)
   print(hashlib.sha256(st.encode()).hexdigest());break
 else:print('no low-fit')
if __name__=='__main__':main()
