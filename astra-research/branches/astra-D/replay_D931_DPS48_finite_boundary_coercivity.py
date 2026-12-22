#!/usr/bin/env python3
"""Check all algebraic poles/infinity projective pair spans and atom valuations."""
from pathlib import Path
from flint import fmpq,fmpq_poly,nmod_mat
from fractions import Fraction as Q
import hashlib,json,numpy as np
from itertools import product,combinations
from collections import Counter
from verify_D873_DPS48_full_tangent import raw,mod

def order(f,g):
 if not f:return 10**6
 if g is None:return -f.degree()
 k=0
 while True:
  q,r=divmod(f,g)
  if r:return k
  k+=1;f=q
def interp(f,g,a,p):
 if not f:return 0
 if g is None:return None
 R=0
 for v in reversed(f.coeffs()):R=(R*a+int(v.numerator)*pow(int(v.denominator),-1,p))%p
 return R
def tests(X,p):
 collisions=[];R=[]
 for a in range(3):
  S=set()
  for i,q in enumerate(X[:,a]):
   j=next((k for k,u in enumerate(q)if u%p),None)
   if j is None:return None
   S.add(tuple(q*pow(int(q[j]),-1,p)%p))
  collisions.append(48-len(S))
 for a,b in [(0,1),(1,2),(2,0)]:
  C=np.einsum('ti,tj->tij',X[:,a],X[:,b]).reshape(48,256)
  R.append(mod(C%p,p).rank())
 A=X[32:].reshape(16,3,4,4);W=np.einsum('aij,bjk,cki->abc',*A.transpose(1,0,2,3))%p
 if not all(W[i,i,i]for i in range(16)):return None
 G=[]
 for a in range(3):
  for i,j in combinations(range(16),2):
   x=[i]*3;y=[j]*3;x[a]=j;y[a]=i
   if W[tuple(x)] and W[tuple(y)]:
    O=np.zeros((16,3),np.int64);O[i,a]=1;O[j,a]=-1;G.append(O.reshape(-1))
 for i in range(16):
  O=np.zeros((16,3),np.int64);O[i]=1;G.append(O.reshape(-1))
 r=mod(np.array(G,np.int64)%p,p).rank()
 status=[]
 for a in range(3):
  S=np.array([(A[i,a]@A[j,(a+1)%3]).reshape(-1)for i,j in product(range(16),repeat=2)],np.int64)
  status.append(mod(S%p,p).rank())
 return collisions,R,r,status
def main():
 P=[Path('verify-D901-DPS48-core-rational-uniformization.json'),
    Path('verify-D922-DPS48-missing-profile-arc.json')]
 T,_,_=raw();OV=[]
 for J in P:
  z=json.loads(J.read_bytes());M={}
  for A in z['factors']:
   a,i=A['axis'],A['slot']
   M[i,a]=(fmpq_poly(list(map(fmpq,A.get('den',A.get('denominator'))))),
          [fmpq_poly(list(map(fmpq,v)))for v in A.get('num',A.get('numerators'))])
  for i,a in product(range(48),range(3)):
   M.setdefault((i,a),(fmpq_poly([1]),[fmpq_poly([int(x)])for x in T[i,a]]))
  d=fmpq_poly([1])
  for g,n in M.values():d=d*g//d.gcd(g)
  E=[]
  for h,k in d.numer().factor()[1]+[(None,1)]:
   q=None if h is None else fmpq_poly(h);vals={i:0 for i in range(48)};A={}
   for (i,a),(d,n) in M.items():
    u=min(order(v,q)for v in n);v=order(d,q)
    vals[i]+=u-v
    if q is None:A[i,a]=[fmpq_poly([z[-u]])for z in n]
    else:A[i,a]=[z//q**u for z in n]
   tag='infinity' if q is None else str(q)
   if any(vals.values()):continue
   for p in (1009,1013,1019,1021,1031,1033,1039,1049,1051):
    try:
     roots=[0]if q is None else [x for x in range(p)if int(h(x))%p==0]
     done=False
     for a in roots:
      X=np.zeros((48,3,16),np.int64)
      for (i,j),R in A.items():
       for k,v in enumerate(R):
        if q is None:
         c=v[0];X[i,j,k]=int(c.numerator)*pow(int(c.denominator),-1,p)%p
        else:X[i,j,k]=interp(v,q,a,p)
      V=tests(X,p)
      if V is not None and V==([0,0,0],[48,48,48],46,[16,16,16]):
       done=True
       break
     if done:break
    except ValueError:continue
   else:p=None;a=None;V=None
   print(J.name,tag,dict(Counter(vals.values())),p,a,V,flush=True)
   E.append(dict(factor=tag,atom_valuation_counts=dict(Counter(vals.values())),witness_prime=p,residue_root=a,projective_modular_tests=V))
  OV.append(dict(source_sha=hashlib.sha256(J.read_bytes()).hexdigest(),boundaries=E))
 st=json.dumps(OV,indent=2)+'\n';Path('replay-D931-DPS48-finite-boundary-coercivity.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest())
if __name__=='__main__':main()
