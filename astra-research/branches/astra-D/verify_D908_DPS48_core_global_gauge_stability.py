#!/usr/bin/env python3
"""Prove the weighted geometric dual orbit lower by exact real algebra."""
from pathlib import Path
from flint import fmpq,fmpq_poly,fmpz_poly
from collections import Counter
import json,hashlib

def sturm(F):
 if F.degree()==0:return 0
 F=fmpq_poly(F);seq=[F,F.derivative()]
 while True:
  G=-(seq[-2]%seq[-1])
  if not G:break
  seq.append(G)
 n=[int(s[s.degree()]>0)*2-1 for s in seq]
 m=[d*(-1)**k.degree()for d,k in zip(n,seq)]
 var=lambda u:sum(a!=b for a,b in zip(u,u[1:]))
 return var(m)-var(n)
def transform(F,k0=2):
 c=[int(v)for v in F.coeffs()][::2];m=(len(c)-1)//2
 assert c==c[::-1] and all(not F[j]for j in range(1,F.degree()+1,2))
 h=fmpz_poly([k0,1]);A=fmpz_poly([2]);B=h;Z=fmpz_poly([c[m]])
 for i in range(1,m+1):
  Z+=c[m+i]*B
  A,B=B,h*B-A
 return Z
def main():
 P=Path('verify-D907-DPS48-core-stability-coefficients.json')
 z=json.loads(P.read_bytes());D=fmpq_poly(list(map(fmpq,z['common_denominator'])))
 out=[]
 for key,K in [('C_phi',512),('C_phi2psi',896)]:
  L=Counter()
  for m,kk in z[key]:
   A=fmpq_poly(list(map(fmpq,kk)))
   if not A[0]:continue
   weight=2*A[0]/D[0];assert weight.denominator==1 and weight>0
   for f,e in A.numer().factor()[1]:L[tuple(f.coeffs())]+=int(weight)*e
  for f,e in D.numer().factor()[1]:L[tuple(f.coeffs())]-=2*K*e
  LL=[(fmpz_poly(list(f)),w)for f,w in L.items()if w]
  assert all(f[0]for f,w in LL)
  p0=fmpz_poly([-1,-2,1]);p1=fmpz_poly([-1,2,1])
  assert sum(F.degree()*e for F,e in LL)==0
  checks=[]
  for t in (1,-1,None):
   a=fmpq(1)
   for F,e in LL:
    b=F(t) if t is not None else F[F.degree()]
    assert b
    a*=abs(fmpq(b,F[0]))**e
   assert a==1
   checks.append([str(t),str(a)])
  assert all(sturm(f)==(2 if f in (p0,p1) else 0)for f,w in LL)
  N=fmpz_poly([0]);M=fmpz_poly([1])
  for f,w in LL:
   N=N*f+w*f.derivative()*M;M*=f
  g=N.gcd(M)
  if g.degree()>0:N=N//g;M=M//g
  # Positivity of H(t) proven on all t by a reciprocal even transform.
  S=fmpz_poly([0,-1,0,1]);H,E=divmod(N,S);assert not E
  sign=int(H[0]>0)*2-1
  A=transform(sign*H)
  assert len(A.coeffs())*4-4==H.degree()
  assert all(v>0 for v in A.coeffs())
  # H(t)=positive sign* t^(deg/2) A(t²+t^-2-2), strictly nonzero even at t=0.
  M0=M(0)
  assert (M%p0).is_zero() and (M%p1).is_zero()
  # Thus M changes sign exactly at the four simple roots p0*p1.
  assert (M.gcd(M.derivative())).degree()==0
  assert -sign*M0>0
  sub=dict(objective=key,base=K,weighted_geometric_product_power=2*K,
    endpoint_checks=checks,derivative_numerator_degrees=[N.degree(),H.degree()],derivative_denominator_degree=M.degree(),
    positive_reciprocal_polynomial_degree=A.degree(),positive_reciprocal_coefficients=[str(q)for q in A.coeffs()],
    product_factors=[([str(q)for q in f.coeffs()],w)for f,w in LL],regular_stationary_finite_points=[-1,0,1])
  out.append(sub)
  print(K,'degree',N.degree(),M.degree(),'min coeff sign',min(A.coeffs())>0,'M at 0 sign',M0>0,flush=True)
 doc=dict(coefficient_sha=hashlib.sha256(P.read_bytes()).hexdigest(),objectives=out)
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D908-DPS48-core-global-gauge-stability.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
