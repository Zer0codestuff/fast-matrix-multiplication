#!/usr/bin/env python3
"""Build a small invariant exact core polynomial system, then try Groebner."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import hashlib,json,numpy as np
from sympy import Matrix,symbols,Poly,groebner,factor
from flint import fmpq_mat
from collections import defaultdict
from verify_D873_DPS48_full_tangent import raw,mod

def main():
 P=Path('scout-D899-DPS48-full-core-symmetry.json');J=Path('verify-D896-fixed-rank-two-core-jets.json')
 z=json.loads(P.read_bytes());j=json.loads(J.read_bytes())
 N=len(j['jets']);V=[[0]*48 for k in range(N)]
 for k,d,L in j['jets']:
  for i,v in L:
   if i<48:V[k][i]=v
 Base=raw()[0][32:].reshape(16,3,16)
 Or=defaultdict(list)
 for A in z['basis']:
  i,a=A['orbit'][0];assert i==0
  Or[a].append(A)
 L={};M0={};Xs=[];Cs=[];Ga=[];map_base={}
 for a,Q0 in sorted(Or.items()):
  H,p=Matrix([r[16*a:16*a+16]for r in V]).rref();H=H[:len(p),:]
  assert len(p)==[4,4,5][a]
  X0=list(symbols(f"x{a}_:"+str(len(p))))
  ii=next(i for i,k in enumerate(p)if V[0][16*a+k]);b0=V[0][16*a+p[ii]]
  Sub={X0[ii]:b0} if a<2 else {}
  X=list(x for x in X0 if x not in Sub)
  Y=Matrix([X0])*H
  G=Matrix([q['coordinates'][0][2]for q in Q0])
  r,q=G.rref();assert len(q)==8
  # The eight independent input coordinates solve for the proper orbit-basis linear combination.
  C=Y[:,list(q)]*G[:,list(q)].inv()
  assert C*G==Y
  C=C.subs(Sub)
  Xs+=X
  map_base.update({h:V[0][16*a+k]for h,k in zip(X0,p)if h not in Sub})
  for j,(i,b,_) in enumerate(Q0[0]['coordinates']):
   D=Matrix([q['coordinates'][j][2]for q in Q0])
   V0=(C*D).applyfunc(lambda p:p.expand())
   assert [int(w.subs(map_base))for w in V0]==Base[i,b].tolist()
   L[i,b]=V0
  for s in combinations(range(4),3):
   for t in combinations(range(4),3):
    K=Matrix(4,4,list(L[0,a]))
    Ga.append(K[list(s),list(t)].det().expand())
  print('input',a,len(X),flush=True)
 assert len(L)==48
 # In each term the factor belongs to one of the three coordinate orbits. Enumerate
 # the linear-basis coefficients of the full expanded trilinear identity.
 order=[[1]+[x for x in Xs if str(x).startswith(f'x{a}_')]for a in range(3)]
 positions=[]
 for k,S in enumerate(order):
  PP=[]
  for i,a in sorted(L):
   Q0=next(q for q in z['basis'] if [i,a] in q['orbit'])['orbit'][0][1]
   if Q0!=k:continue
   PP.append((i,a))
  assert len(PP)==16
  positions.append(dict(PP))
 T=[]
 for k in range(3):
  C=np.zeros((len(order[k]),16,16),dtype=object)
  for i,a in positions[k].items():
   for j,w in enumerate(L[i,a]):
    Cr=Poly(w,*Xs)
    for l,x in enumerate(order[k]):
     C[l,i,j]=Q(str(Cr.coeff_monomial(x)))
  T.append(C)
 pden=1
 from math import lcm
 for k in range(3):
  d=lcm(*(x.denominator for x in T[k].flat));pden*=d;T[k]=np.array(T[k]*d,dtype=np.int64)
 Mo=[];Out=[]
 for u,v,w in product(*(range(len(K))for K in T)):
  Z=np.zeros((16,16,16),np.int64);Y=[T[0][u],T[1][v],T[2][w]]
  for i in range(16):
   A=[None]*3
   for k in range(3):A[positions[k][i]]=Y[k][i]
   Z+=np.einsum('i,j,k->ijk',*A)
  if u==v==w==0:Z-=pden*np.einsum('ti,tj,tk->ijk',*Base.transpose(1,0,2))
  Mo.append(order[0][u]*order[1][v]*order[2][w]);Out.append(Z.reshape(-1))
 O=np.array(Out,np.int64).T
 Z,n=fmpq_mat(*O.shape,O.reshape(-1).tolist()).rref()
 print('equation rank',n,'among',len(Mo),'monomials',flush=True)
 polys=[sum(Q(str(Z[i,j]))*h for j,h in enumerate(Mo)) for i in range(n)]
 S=polys+list(set(Ga)-{0})
 assert all(e.subs(map_base)==0 for e in S)
 doc=dict(variables=list(map(str,Xs)),base={str(k):str(v)for k,v in map_base.items()},
          orbit_model_hash=hashlib.sha256(P.read_bytes()).hexdigest(),number_Brent_independent=n,
          equations=list(map(str,S)),factors=[(i,a,list(map(str,M)))for (i,a),M in sorted(L.items())])
 fn=Path('scout-D900-DPS48-core-reduced-polynomials.json')
 out=json.dumps(doc,indent=2)+'\n';fn.write_text(out)
 print(hashlib.sha256(out.encode()).hexdigest(),len(S),flush=True)
 for q in [1009]:
  for order0 in ('grevlex','lex'):
   B=groebner(S,*Xs,order=order0,method='f5b',modulus=q)
   print(q,order0,'length',len(B),'dim0',B.is_zero_dimensional,flush=True)
   doc[order0]=list(map(str,B))
   Path('scout-D900-DPS48-reduced-core-groebner-mod1009.json').write_text(json.dumps(doc,indent=2)+'\n')
if __name__=='__main__':main()
