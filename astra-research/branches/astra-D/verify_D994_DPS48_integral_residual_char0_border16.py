#!/usr/bin/env python3
"""Track the known exact five-parameter splice into the triple exterior exceptional point."""
from pathlib import Path
import numpy as np,json
from itertools import product
from flint import fmpq as Q,fmpq_poly
from collections import Counter

def arr(X,shape):
 A=np.empty(shape,object)
 for k,v in enumerate(X):A.flat[k]=v
 return A
def poly(M):return fmpq_poly(M)
def val(F):return next((i for i in range(len(F))if F[i]),10**6)
def valm(A):return min(val(f)for f in A.flat)
def power(m):return poly([0]*m+[1])
def slow(f,i):return f[i] if i>=0 else Q(0)

def main():
 P=Path('verify-D887-DPS48-five-parameter-splice.json');J=json.loads(P.read_bytes())
 r=J['channels_per_slot'];cuts=np.r_[0,np.cumsum(r)]
 def build(x0,x2,e0,e2,e1=0):
  L=[];R=[];D=[]
  for a,X in enumerate(J['local_vertex_tapes']):
   Y=1 if a==1 else (e0 if a==0 else e2);x=x0 if a==0 else x2
   DD=J['denominators'][a]
   if a==1:
    T=poly([-2])+power(e1)if e1 else poly([-2])
    def spell(k):return T**k[0]
   else:
    # Each input is homogeneous-clipped from the same raw degree in old y.
    m=max(k[1]for rr in (X['L_channels'],X['R_channels'],DD)for k,v in rr)
    def spell(k):return Q(x)**k[0]*power(Y*(m-k[1]))
   D.append(sum(spell(k)*v for k,v in DD)*X['scale'])
   for dest,key in [(L,'L_channels'),(R,'R_channels')]:
    M=[poly([])for _ in range(256)]
    assert cuts[-1]==64
    for k,W in X[key]:
     h=spell(k)
     for i,v in W:M[i]+=h*v
    dest.append(arr(M,(64,4)))
  Z=[];E=[]
  for a in range(3):
   b=(a+1)%3
   Z.append([L[a][cuts[i]:cuts[i+1]].T@R[b][cuts[i]:cuts[i+1]]for i in range(48)])
   E.append(D[a]*D[b])
  vals=[]
  for i in range(48):
   v=[valm(Z[a][i])-val(E[a])for a in range(3)]
   vals.append(v)
  return Z,E,vals,D
 from scout_D991_DPS48_triple_exceptional_slope_orbit import ex
 from flint import fmpq_mat
 D0=json.loads(Path('verify-D956-DPS48-exterior-exceptional-divisor.json').read_bytes())['axes']
 E0=np.eye(16,dtype=np.int64).astype(object).reshape(16,4,4)
 def qinv(A):
  Q0=fmpq_mat(4,4,list(A.flat)).inv()
  return arr(Q0.entries(),(4,4))
 def canon(Z,E,r):
  P=[];G=[]
  for a in range(3):
   S=[]
   for i in range(32):
    Q0=[arr((f[val(E[b])]/E[b][val(E[b])]for f in Z[b][i].flat),(4,4))for b in (a,(a+1)%3,(a+2)%3)]
    S.append(Q0[0]@Q0[1]@Q0[2])
   V=np.stack(S);W=ex(a,r[a],D0)
   M=(E0[:,None]@V[None]-W[None]@E0[:,None]).reshape(16,512).T
   F,u=fmpq_mat(512,16,list(M.flat)).rref();assert u==15
   piv=[next(j for j in range(16)if F[i,j])for i in range(15)];n=next(j for j in range(16)if j not in piv)
   V=[Q(0)]*16;V[n]=Q(1)
   for i,j in enumerate(piv):V[j]=-F[i,n]
   B=arr(V,(4,4));G.append(B)
   assert fmpq_mat(4,4,V).det()
  return G
 def v2(x):
  if not x:return 10000
  a,b=abs(int(x.numerator)),int(x.denominator)
  return int((a&-a).bit_length()-(b&-b).bit_length())
 def series(u,D,d,K):
  a=val(u);b=val(D)
  if a==10**6:return [Q(0)]*(K+1)
  A=[]
  for n in range(K+1):
   v=(u[d+b+n] if d+b+n>=0 else Q(0))-sum(D[b+k]*A[n-k]for k in range(1,n+1))
   A.append(v/D[b])
  return A
 Z,E,V,D=build(0,-2,1,1,0);r=[Q(1),Q(-1),Q(1)];G=canon(Z,E,r);I=[qinv(A)for A in G]
 M=[[G[a]@Z[a][i]@I[(a+1)%3]for i in range(48)]for a in range(3)]
 from itertools import combinations
 for a in range(3):
  for i in range(48):
   X=M[a][i];w=val(E[a]);v=valm(X)
   assert v==w+V[i][a]
   if i<32:assert v==w
 assert all(sum(V[i])==-2 for i in range(32,48))
 F=[ex(a,r[a],D0)for a in range(3)]
 # The exterior limit is the exact normalized trace-one incidence tuple, not just its individual rays.
 for i in range(32):
  W=[arr((f[val(E[a])]/E[a][val(E[a])]for f in M[a][i].flat),(4,4))for a in range(3)]
  for a in range(3):
   assert np.array_equal(W[a]@W[(a+1)%3]@W[(a+2)%3],F[a][i])
 S=[M[a]for a in range(3)];D1=E[0]*E[1]*E[2]
 k0=0
 for i,j,k in product(range(16),repeat=3):
  f=sum(S[0][h].flat[i]*S[1][h].flat[j]*S[2][h].flat[k]for h in range(48))
  t=int(i%4==j//4 and j%4==k//4 and k%4==i//4)
  assert f==t*D1
  k0+=1
 R0=[np.array([np.eye(4,dtype=np.int64),*np.array(F[a],np.int64)],np.int64)for a in range(3)]
 assert all(all(v.denominator==1 for v in U.flat)for U in F)
 R0[0][1:]*=-1
 W=np.einsum('hij,hkl,hmn->ilknmj',*R0).reshape(-1)
 z=json.loads(Path('verify-D961-DPS48-universal-binary-residual.json').read_bytes())
 B=np.zeros(4096,np.int64)
 for j,u in z['full_integral_nonzero_residual']:B[j]=u
 assert np.array_equal(W%2,B%2)
 T=dict(source='D887',boundary_slopes=list(map(str,r)),parameterization=['old X0=0','old X2=-2','old Y0=old Y2=1/t','old middle t=-2'],
        exact_brent_polynomials=k0,all_core_atom_pole_order=2,exact_geometric_border_upper_over_Qbar=16,
        integral_constant_residual_nonzeros=[[int(i),int(v)]for i,v in enumerate(W)if v],
        reduction_mod2_equals_D961=True,characteristic2_border_bound_not_claimed=True,
        fixed_matrix_gauges=[list(map(str,g.flat))for g in G],denominators=[list(map(str,f.coeffs()))for f in E],
        core_polynomial_numerators=[[[list(map(str,f.coeffs()))for f in M[a][i].flat]for i in range(32,48)]for a in range(3)])
 import hashlib
 f=Path('verify-D994-DPS48-integral-residual-char0-border16.json');s=json.dumps(T,separators=(',',':'))+'\n';f.write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest(),'Laurent identity checks',k0,'nonzeros',np.count_nonzero(W),flush=True)
if __name__=='__main__':main()
