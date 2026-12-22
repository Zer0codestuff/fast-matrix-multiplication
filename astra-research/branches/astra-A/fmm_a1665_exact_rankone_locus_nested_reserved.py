"""Exact projective rank-one loci of six-direction reserved cores."""
from pathlib import Path
import itertools as it,json
import sympy as sp
D=json.loads(Path('FMM-A1650-two-hyperplanes-reserved-core.json').read_text())
R=[]
for d in D:
 x=sp.symbols('x:6');H={(i,j,k):sp.Rational(v)for i,j,k,v in d['tensor']}
 A=sp.Matrix(7,8,lambda j,k:sum(x[i]*H.get((i,j,k),0)for i in range(6)))
 pol=list({sp.Poly(A[i,j]*A[v,k]-A[i,k]*A[v,j],*x,domain=sp.QQ).monic().as_expr()
           for (i,v),(j,k)in it.product(it.combinations(range(7),2),it.combinations(range(8),2))if A[i,j]*A[v,k]-A[i,k]*A[v,j]})
 G=sp.groebner(pol,*x,domain=sp.QQ,order='grevlex')
 charts=[]
 for i in range(6):
    V=sp.groebner([a.subs(x[i],1)for a in G],*x[:i],*x[i+1:],domain=sp.QQ,order='grevlex')
    charts.append(list(map(str,V)))
 h,m=d['h'],d['m']
 print(h,m,'minors',len(pol),'basis',list(G),'charts dims',list(map(len,charts)),flush=True)
 R.append(dict(h=h,m=m,basis=list(map(str,G)),charts=charts))
with Path('FMM-A1665-exact-rankone-locus-nested-reserved.json').open('x')as file:json.dump(R,file)
