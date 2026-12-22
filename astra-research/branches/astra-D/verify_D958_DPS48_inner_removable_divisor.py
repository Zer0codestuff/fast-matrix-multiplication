#!/usr/bin/env python3
"""Resolve the one reciprocal slot pole at the inner regular-exterior torus divisor."""
from pathlib import Path
import numpy as np,json,hashlib
from math import lcm
from itertools import product,combinations
from flint import fmpq as Q,fmpq_poly,fmpz_poly,nmod_mat
from verify_D873_DPS48_full_tangent import raw
from verify_D934_DPS48_six_palette_residual_support import make_poly,R,x,y
from verify_D858_fixed_output_dps_arc import det

def main():
 P='verify-D881-DPS48-fixed-U-rational-surface.json'
 Y,order=make_poly(P);z=json.loads(Path(P).read_bytes());assert order==[1,2,0]
 T,ds,_=raw();U=T[:,0].reshape(48,4,4).astype(object)
 X=Y[:,0];Z=Y[:,1];g=x-y+1
 D=R.from_dict({tuple(k):q for k,q in z['denominator']})
 d,r=divmod(D,g);assert not r
 def ev(A):
  m=fmpq_poly([0,1]);return sum(c*m**i*(1+m)**j for (i,j),c in A.to_dict().items()) or fmpq_poly()
 def div(A,s):
  u,r=divmod(A,s);assert not r
  return u
 VV=[[None]*48 for a in range(3)]
 for i in range(48):
  VV[0][i]=[fmpq_poly([int(v)])for v in U[i].flat]
  VV[1][i]=[ev(div(v,g if i!=42 else R.constant(1)))for v in X[i].flat]
  VV[2][i]=[ev(div(v,g if i!=42 else g*g))for v in Z[i].flat]
 D0=ev(d);assert D0
 D0n=D0.numer()
 def primitive(A):
  G=fmpq_poly()
  for v in A:
   if v:G=G.gcd(v)
  assert G
  P0=[v//G for v in A]
  den=lcm(*(int(v.denominator)for f in P0 for v in f.coeffs()))
  return [(den*v).numer()for v in P0]
 GG=[[primitive(v)for v in E]for E in VV]
 def strip(A):
  while A:
   g=A.gcd(D0n)
   if g.degree()==0:return A
   A//=g
  return A
 collisions=[]
 for a in range(3):
  S=GG[a]
  for i,j in combinations(range(48),2):
   g=fmpz_poly()
   for k,l in combinations(range(16),2):
    v=S[i][k]*S[j][l]-S[i][l]*S[j][k]
    if v:g=g.gcd(strip(v))
    if g.degree()==0:break
   if g.degree()!=0:collisions.append(dict(axis=a,labels=(i,j),residual_polynomial=list(map(int,g.coeffs()))))
 print('removable one H divisor',D0,'collisions',collisions,flush=True)
 M=[]
 for a in range(3):
  b=(a+1)%3
  R0=[[GG[a][i][k]*GG[b][i][l]for i in range(48)]for k,l in product(range(16),repeat=2)]
  u=fmpz_poly();W=[]
  for t in (0,1,2,3,4,5,7,9,13,19,23,41,101):
   q=1009
   D1=np.array([[int(v(t))%q for v in r]for r in R0],np.int64).T
   B,k=nmod_mat(48,256,D1.reshape(-1).tolist(),q).rref()
   if k<48:continue
   I=[next(j for j in range(256)if B[i,j])for i in range(48)]
   d0=det([R0[i]for i in I]);assert d0 and int(d0(t))%q
   u=u.gcd(strip(d0));W.append([t,I,int(d0.degree())])
   if u.degree()==0:break
  print('pair',a,(a+1)%3,'degree status',u.degree(),flush=True)
  extra=[]
  assert u
  for f,e in u.factor()[1]:
   ok=False
   for q in (1009,1013,1019,1021):
    for t in (t for t in range(q)if int(f(t))%q==0):
     if int(f.derivative()(t))%q==0:continue
     D1=np.array([[int(v(t))%q for v in r]for r in R0],np.int64).T
     B,k=nmod_mat(48,256,D1.reshape(-1).tolist(),q).rref()
     if k<48:continue
     I=[next(j for j in range(256)if B[i,j])for i in range(48)]
     extra.append(dict(factor=list(map(int,f.coeffs())),exponent=int(e),prime=q,root=t,minor_rows=I))
     ok=True;break
    if ok:break
   assert ok,(a,f)
  M.append(dict(axes=[a,b],sample_minor_degree=W,gcd=list(map(int,u.coeffs())),all_residual_factors_ruled_out=extra))
 Ta=np.einsum('ti,tj,tk->ijk',*T.transpose(1,0,2))
 for k,l,m in product(range(16),repeat=3):
   assert sum(VV[0][i][k]*VV[1][i][l]*VV[2][i][m] for i in range(48))==int(Ta[k,l,m])*D0**2
 for i in range(48):
   g=sum(VV[0][i][4*k+l]*VV[1][i][4*l+m]*VV[2][i][4*m+k] for k,l,m in product(range(4),repeat=3))
   assert g==int(np.prod(ds))*(1 if i<32 else 2)*D0**2,(i,g)
 O=dict(source=P,raw_axis_integer_scales=ds,reciprocal_slot=42,divisor='old_x-old_y+1',nonzero_new_denominator=list(map(str,D0.coeffs())),
     rays=collisions,paired_spans=M,brent_checks=4096,active_terms=48,exact_self_traces=[1]*32+[2]*16,
     rebalanced_polynomial_numerators=[[[list(map(str,v.coeffs()))for v in A]for A in L]for L in VV])
 f=Path('verify-D958-DPS48-inner-removable-divisor.json')
 st=json.dumps(O,indent=2)+'\n';f.write_text(st);print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
