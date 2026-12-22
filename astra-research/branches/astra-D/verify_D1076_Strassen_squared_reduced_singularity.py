#!/usr/bin/env python3
"""Find an exact separable dual witness of a crossed-gauge quadratic obstruction."""
from pathlib import Path
from itertools import product
from flint import fmpz_mat
import numpy as np,json,hashlib
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
def spec(m,a,v):
 x=m.copy();x[a]=v
 A,B,C=x.reshape(3,4)
 return (A[:,None,None]*B[None,:,None]*C[None,None,:]).ravel()
def exact_kernel(X):
 Q,n=fmpz_mat(X.tolist()).nullspace()
 return np.array([[int(Q[j,i])for j in range(len(X.T))]for i in range(n)],np.int64)
def main():
 K,J=standard();K=K.reshape(7,3,2,2)
 Js=J.reshape(7,3,4,64).transpose(1,0,2,3).reshape(3,28,64)
 d=[]
 for va,vb in product(range(3),repeat=2):
  # Outer localized gauge changes va,va-1; inner localized gauge changes vb,vb-1.
  A=(va,(va-1)%3);B=(vb,(vb-1)%3)
  for a,b in product(A,B):
   if a==b:continue
   other=[(i,j)for i,j in product(A,B)if i!=j and (i,j)!=(a,b)]
   # Outer covector kills all but a. Inner covector kills a and remaining other inner direction(s) with outer a.
   C={a}|{j for i,j in other if i==a}
   if b in C:continue
   O=exact_kernel(Js[[i for i in range(3)if i!=a]].reshape(-1,64))
   I=exact_kernel(Js[sorted(C)].reshape(-1,64))
   for t,e in product(range(7),range(4)):
    E=np.eye(4,dtype=np.int64)[e].reshape(2,2)
    X=E@K[t,a]if a==va else -K[t,a]@E
    x=spec(K[t],a,X);p=O@x
    if not np.any(p):continue
    for i,f in product(range(7),range(4)):
     F=np.eye(4,dtype=np.int64)[f].reshape(2,2)
     Y=F@K[i,b]if b==vb else -K[i,b]@F
     y=spec(K[i],b,Y);q=I@y
     if not np.any(q):continue
     ov=O[np.flatnonzero(p)[0]];iv=I[np.flatnonzero(q)[0]]
     z0=int(ov@x);z1=int(iv@y)
     exp=0
     for a1,b1 in product(A,B):
      if a1==b1:continue
      X1=E@K[t,a1]if a1==va else -K[t,a1]@E
      Y1=F@K[i,b1]if b1==vb else -K[i,b1]@F
      exp+=int(ov@spec(K[t],a1,X1))*int(iv@spec(K[i],b1,Y1))
     assert exp==z0*z1 and exp
     assert all(not np.any(Js[q]@ov) or not np.any(Js[q]@iv) for q in range(3))
     d.append(dict(outer_vertex=va,inner_vertex=vb,outer_atom=t,inner_atom=i,E=e,F=f,
        outer_derivative_axis=a,inner_derivative_axis=b,outer_dual=ov.tolist(),inner_dual=iv.tolist(),
        outer_eval=z0,inner_eval=z1,cross_second_order=exp))
     print(d[-1],flush=True);break
    else:continue
    break
 f=Path('verify-D1076-Strassen-squared-crossed-gauge-singularity.json');s=json.dumps(d,indent=2)+'\n';f.write_text(s)
 print('certs',len(d),'values',sorted(set(q['cross_second_order']for q in d)),hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
