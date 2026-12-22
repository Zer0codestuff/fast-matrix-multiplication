"""Planes meeting all six cover spaces: linear Pluecker reduction plus exact quadric solve."""
from pathlib import Path
import itertools as it,json
import sympy as sp
D=json.loads(Path('FMM-A1552-all-exterior-parameters-sharp-ratio-cones-result.json').read_text())
R=[]
for d in D:
 h=d['axis'];V=[sp.Matrix(G['rows']).applyfunc(sp.Rational)for G in d['maximal_exceptional_spaces']if len(G['rows'])==3]
 assert len(V)==6;P=list(it.combinations(range(8),2));J=list(it.combinations(range(8),5));T=[]
 for A in V:
  Z={z:A[:,list(z)].det()for z in it.combinations(range(8),3)}
  for t in J:
   r=[]
   for (i,j) in P:
    if i not in t or j not in t:r.append(0);continue
    s0=tuple(k for k in t if k not in (i,j));l=sum(u>v for u,v in it.product((i,j),s0));r.append(Z[s0]*(-1)**l)
   T.append(r)
 T=sp.Matrix(T);N=T.nullspace();dim=len(N);Q=sp.Matrix.hstack(*N)if N else sp.zeros(28,0)
 X=sp.symbols('v:'+str(dim));B={I:sum(a*b for a,b in zip(r,X))for I,r in zip(P,Q.tolist())}
 eqs=[]
 for i,j,k,l in it.combinations(range(8),4):
    p=sp.expand(B[i,j]*B[k,l]-B[i,k]*B[j,l]+B[i,l]*B[j,k])
    if p:eqs.append(p)
 bases=[];active=[]
 if dim:
    G=sp.groebner(eqs,*X,domain=sp.QQ,order='grevlex')
    for i in range(dim):
        G0=sp.groebner([u.subs(X[i],1)for u in G],*X[:i],*X[i+1:],domain=sp.QQ) if dim>1 else ([1] if any(u.subs(X[i],1)for u in G) else [])
        if list(G0)!=[1]:active.append(i)
        bases.append(list(map(str,G0)))
 else:G=[]
 print(h,'linear dim',dim,'quadrics',len(eqs),'basis',list(G),'active charts',active,flush=True)
 R.append(dict(h=h,plucker_cols=[[str(x)for x in r]for r in Q.tolist()],rank=T.rank(),quadric_basis=list(map(str,G)),charts=bases,active=active))
with Path('FMM-A1678-six-cover-grassmann-intersection.json').open('x')as file:json.dump(R,file)
