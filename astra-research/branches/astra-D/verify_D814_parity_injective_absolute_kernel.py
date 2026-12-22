#!/usr/bin/env python3
"""Certify Walsh parity compression; derive exact classical 2x2 injective norm."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import numpy as np
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path('../astra-F/f303-replay').resolve()))
import check_macro_operator as R

def ldl(G,target):
 n=len(G)
 A=[[target*int(i==j)-int(G[i,j]) for j in range(n)]for i in range(n)]
 ans=[]
 for i in range(n):
    v=Q(A[i][i]); assert v>0
    ans.append(v)
    for j in range(i+1,n):
      for k in range(i+1,n):
        A[j][k]-=A[j][i]*Q(A[k][i])/v
 return min(ans)
def cartesian_norm_lower(T,a,b,c):
 v=sum(int(T[i,j,k])*a[i]*b[j]*c[k] for i,j,k in product(range(len(T)),repeat=3))
 return Q(v*v,8*sum(a[i]**2 for i in range(len(T)))*sum(b[i]**2 for i in range(len(T)))*sum(c[i]**2 for i in range(len(T))))
def run(bank,n,lower,cap,fixed):
 E=np.array(R.kernel(bank),dtype='int64')
 assert E.shape==(n*n,)*3
 xor=n+1
 P=np.arange(n*n)^xor
 assert np.array_equal(E,E[np.ix_(P,P,P)])
 r=np.array([i for i in range(n*n) if i<(i^xor)])
 O=np.eye(n*n,dtype='int64')
 U=[O[r]+O[r^xor],O[r]-O[r^xor]]
 T={}
 for i,j,k in product(range(2),repeat=3):
    K=np.einsum('pi,qj,rk,ijk->pqr',U[i],U[j],U[k],E,optimize=True)
    T[i,j,k]=K
    if (i+j+k)%2:assert not np.any(K)
 G=T[0,0,0]
 q=cartesian_norm_lower(G,*fixed)
 assert q>lower**2 and 2*cap<lower
 odd=[]
 for I in [(0,1,1),(1,0,1),(1,1,0)]:
    s=[]
    for j in range(3):
       m=np.moveaxis(T[I],j,0).reshape(n*n//2,-1)
       assert int(np.abs(m).max())**2*m.shape[1]<2**63
       s.append(m@m.T)
    z=[]
    for i,B0 in enumerate(s):
       try:z.append([i,str(ldl(B0,8*cap**2))])
       except AssertionError:pass
    assert z
    odd.append(dict(block=I,upper=str(cap),successful_min_pivots_by_flattening=z))
 return G,dict(dimension=n,absolute_kernel_shape=list(E.shape),reduced_kernel_shape=list(G.shape),
               physical_xor=[1,1,1],tensor_axis_xor=xor,even_lower_test=[list(v)for v in fixed],
               even_lower_test_squared=str(q),odd=odd,Gram_normalization_factor=8,
               unnormalized_even=G.tolist())
def main():
 B=list(zip(R.U,R.V,R.C));gs=(0,3,2,3,2,1,1)
 M=[tuple(R.kron(a,b) for a,b in zip(s,R.state(t,g))) for s,g in zip(B,gs) for t in B]
 assert R.brent(B,2)==64 and R.brent(M,4)==4096
 G,b=run(B,2,Q(49,10),Q(12,5),([1,0],)*3)
 assert G.tolist()==[[[14,4],[4,2]],[[4,2],[2,0]]]
 # Search independently certifies that r lies inside this rational bracket.
 d=Q(314,1000);e=Q(315,1000);p=lambda z:z**3+4*z**2+5*z-2
 assert p(d)<0<p(e)
 def witness(x):
    return (7+6*x+3*x*x)**2/(2*(1+x*x)**3)
 # Refine the positive root using exact signs and monotonicity.
 for _ in range(48):
    m=(d+e)/2
    if p(m)>0:e=m
    else:d=m
 flo=(7+6*d+3*d*d)**2/(2*(1+e*e)**3)
 fhi=(7+6*e+3*e*e)**2/(2*(1+d*d)**3)
 assert Q('5.63716585')**2<flo<fhi<Q('5.63716587')**2
 b.update(dict(injective_identity='(7+6r+3r^2)/(sqrt(2)*(1+r^2)^(3/2))',
               exact_unique_positive_root_polynomial=[1,4,5,-2],
               exact_enclosure=['5.63716585','5.63716587']))
 w=([10,8,7,3,3,7,10,8],[10,10,4,4,4,4,10,10],[8,9,4,4,2,5,10,6])
 Z,m=run(M,4,Q(22),Q(10),w)
 assert len(Z)==8
 Path('verify-D814-parity-injective-absolute-kernel.json').write_text(json.dumps(dict(base=b,macro=m),indent=2)+'\n')
 print(json.dumps(dict(base=b['exact_enclosure'],macro_even_lower_test=m['even_lower_test_squared'],reduced_shape=m['reduced_kernel_shape'])))
if __name__=='__main__':main()
