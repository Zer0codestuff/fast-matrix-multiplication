#!/usr/bin/env python3
"""Materialize all finite atom limits attaining the global stability lower."""
from pathlib import Path
from flint import fmpq,fmpq_poly
from itertools import product
from verify_D873_DPS48_full_tangent import raw
import json,hashlib,numpy as np

def C(F,t):
 if t is None:
    u=max(x.degree()for x in F)
    return -u,[x[u]for x in F]
 r=F[:];u=0;z=fmpq_poly([-t,1])
 while not any(R(t)for R in r):
    assert any(r)
    r=[R//z for R in r];u+=1
 return u,[R(t)for R in r]
def matnum(z):
 H={};D={}
 for A in z['factors']:
  a=A['axis'];i=A['slot'];H[i,a]=[fmpq_poly(list(map(fmpq,s)))for s in A['numerators']]
  D[i,a]=fmpq_poly(list(map(fmpq,A['denominator'])))*(1 if a==0 else 4)
 return H,D
def main():
 P=Path('verify-D901-DPS48-core-rational-uniformization.json');z=json.loads(P.read_bytes())
 J=Path('verify-D908-DPS48-core-global-gauge-stability.json')
 H,D=matnum(z)
 Q,ds,_=raw();B=Q.reshape(48,3,4,4);src=np.einsum('ti,tj,tk->ijk',*Q.transpose(1,0,2))
 T=[]
 for t in (0,-1,1,None):
  Y=np.empty((48,3,4,4),dtype=object);orders=[]
  for i,a in product(range(32),range(3)):
   for k,h in enumerate(B[i,a].flat):Y[i,a].flat[k]=fmpq(int(h),ds[a])
  for i in range(32,48):
   V=[];d=0;q=fmpq(1)
   for a in range(3):
    va,v=C(H[i,a],t);wa,w=C([D[i,a]],t)
    d+=va-wa;q/=w[0];V.append(v)
   assert d>=0
   orders.append(d)
   if d:q=0
   for a in range(3):
    for k,v in enumerate(V[a]):Y[i,a].flat[k]=v*(q if a==0 else 1)
  Eq=np.zeros((16,16,16),dtype=object);Q0=Y.reshape(48,3,16)
  for a,b,c in product(range(16),repeat=3):
   Eq[a,b,c]=sum(Q0[i,0,a]*Q0[i,1,b]*Q0[i,2,c]for i in range(48))
   assert Eq[a,b,c]*np.prod(ds)==int(src[a,b,c])
  phi=psi=0
  for a,b,c in Y:
   u,v,w=[sum(x*x for x in A.flat)for A in (a,b,c)]
   phi+=u*v*w
   psi+=sum(x*x for x in (a@b).flat)*w
  assert phi==512 and phi+2*psi==896
  Z=[]
  for a in range(3):
   A=[]
   for V in Q0[:,a]:
    v=next(x for x in V if x)
    A.append(tuple(str(x/v)for x in V))
   Z.append(len(set(A)))
  count=48-sum(u>0 for u in orders)
  print(t,count,phi,phi+2*psi,Z,flush=True)
  T.append(dict(t=str(t),product_count=count,core_orders=orders,physical_palette_count=Z,
    phi=str(phi),phi_plus_2psi=str(phi+2*psi),atom_factors=[[[str(v)for v in A.flat]for A in row]for row in Y]))
 doc=dict(arc_sha=hashlib.sha256(P.read_bytes()).hexdigest(),stability_sha=hashlib.sha256(J.read_bytes()).hexdigest(),all_boundary=T)
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D910-DPS48-core-stability-boundary.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
if __name__=='__main__':main()
