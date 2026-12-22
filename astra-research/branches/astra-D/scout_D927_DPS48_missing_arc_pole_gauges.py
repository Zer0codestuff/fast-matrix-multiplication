#!/usr/bin/env python3
"""Try physical Puiseux regularization of the divergent rank-profile exact arc."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from flint import fmpq,fmpq_poly
from sympy import Matrix
from scipy.optimize import linprog
from fractions import Fraction as Q
import hashlib,json,numpy as np

def main():
 P=Path('verify-D922-DPS48-missing-profile-arc.json')
 J=Path('scout-D913-DPS48-profile-symmetry-tangent.json')
 K=Path('scout-D914-DPS48-profile-one-dimensional-characters.json')
 z=json.loads(P.read_bytes());j=json.loads(J.read_bytes());k=json.loads(K.read_bytes())
 selected=[h['label'] for h,v in zip(j['orbit'],k['lines'][2]['flags'])if v==1 and not h['odd']]
 D=sorted(Path('.').glob('scout-D882-DPS48-axis-reflection-*json'))
 def read(f):
  u=json.loads(Path(f).read_bytes());return [Matrix(4,4,v)for v in u['physical_gauges']]
 H=read(D[0]);s=[1,0,2];S=[]
 for f in selected:
  G=read(f);S.append([G[a]*H[(s[a]+1)%3].inv().T for a in range(3)])
 F=[];spaces=[];dims=[]
 for a in range(3):
  GG=[G[a]for G in S];assert all(G.T*G==(G.T*G)[0,0]*Matrix.eye(4)for G in GG)
  M=[];B=[]
  for i,j in combinations_with_replacement(range(4),2):
   E=Matrix.zeros(4);E[i,j]=E[j,i]=1;B.append(E);M.append([x for k in GG for x in k*E-E*k])
  W=Matrix(M).T.nullspace()
  C=[sum([d*b for d,b in zip(u,B)],Matrix.zeros(4))for u in W]
  K0=sum([2**i*G for i,G in enumerate(C)],Matrix.zeros(4))
  assert len(K0.eigenvals())==len(C)
  F.append([])
  for l,m,V in sorted(K0.eigenvects(),key=lambda z:z[0]):
   G=Matrix.hstack(*V);P0=G*(G.T*G).inv()*G.T
   F[a].append(np.array([fmpq(str(x))for x in P0],object).reshape(4,4))
  dims.append(len(F[a]));spaces.append([[str(x) for x in P0.flat] for P0 in F[a]])
 print('projector dims',dims,flush=True)
 M={};D={}
 for A in z['factors']:
  a,i=A['axis'],A['slot']
  H0=np.empty((4,4),dtype=object)
  for j,v in enumerate(A['num']):H0.flat[j]=fmpq_poly(list(map(fmpq,v)))
  D[i,a]=fmpq_poly(list(map(fmpq,A['den'])))
  M[i,a]=[[A@H0@B for B in F[(a+1)%3]]for A in F[a]]
 def order(f,g):
  if not f:return 10**6
  k=0
  while True:
   q,r=divmod(f,g)
   if r:return k
   k+=1;f=q
 res=[]
 for g0 in [[-1,-2,1],[-1,2,1],[1,0,1]]:
  g=fmpq_poly(g0);orders={}
  for (i,a),A in M.items():
   v=order(D[i,a],g)
   orders[i,a]=[[min(order(f,g)for f in B.flat)-v for B in row]for row in A]
  # Potentials x are exponents of G, not SPD. Sum along each possible block triple.
  offs=[0,dims[0],dims[0]+dims[1]]
  S=[]
  for i in range(48):
   V=[[ (j,k,v)for j,row in enumerate(orders[i,a])for k,v in enumerate(row)if v<1000]for a in range(3)]
   for pairs in product(*V):
    e=[0]*sum(dims);o=0
    for a,(j,k,v) in enumerate(pairs):
     e[offs[a]+j]+=1;e[offs[(a+1)%3]+k]-=1;o+=v
    S.append([i,tuple(e),o])
  Min={}
  for i,e,o in S:Min[e]=min(Min.get(e,o),o)
  def solve(i0):
   C=[];b=[];N=len(offs)+sum(dims)
   vals=S if i0 is not None else [[-2,e,o]for e,o in Min.items()]
   for i,e,o in vals:
    if i0 is not None:e=e+(-int(i==i0),)
    C.append([-v for v in e]);b.append(o)
   c0=[0]*sum(dims)+([-1]if i0 is not None else [])
   q=linprog(c0,A_ub=C,b_ub=b,bounds=[(None,None)]*len(c0),method='highs')
   if not q.success:return dict(status=q.status,message=q.message)
   r=[Q(str(v)).limit_denominator(10000)for v in q.x]
   assert all(sum(a*x for a,x in zip(U,r))<=v for U,v in zip(C,b))
   return dict(status=0,x=list(map(str,r)),value=str(r[-1])if i0 is not None else None)
  t=solve(None)
  print('g',g,'basic',t,flush=True)
  full=[]
  if t['status']==0:
   for i in range(48):
    u=solve(i)
    full.append([i,u])
    if u['status']==0 and Q(u['value'])>0:print('DISCARD',g,i,u,flush=True)
  res.append(dict(pole=g0,baseline=t,positive_atom_attempts=full,valuation_ineq=[(i,e,o)for i,e,o in S]))
 doc=dict(arc_sha=hashlib.sha256(P.read_bytes()).hexdigest(),groups=dims,projectors=spaces,poles=res)
 st=json.dumps(doc,indent=2)+'\n';Path('scout-D927-DPS48-missing-arc-pole-gauges.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
