"""Look for a small exact polynomial certificate of each rank-one-locus hyperplane."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from sympy import Matrix,eye,symbols,Poly,groebner,factor_list,zeros
from fractions import Fraction
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, json,random
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True)
P.add_argument('--max-power',type=int,default=5)
a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
records=json.loads(Path(a.source).read_text())
def zero(m):return not any(m)
def mult(A,B):
    C={}
    for e,v in A.items():
        for f,u in B.items():
            w=tuple(x+y for x,y in zip(e,f));z=C.get(w,0)+u*v
            if z:C[w]=z
            else:C.pop(w,None)
    return C
def reducer(F,G):
    z={};F=F.copy()
    while F:
        m=max(F)
        if m not in G:break
        u=F[m];g,p=G[m]
        for j,q in g.items():
            w=F.get(j,0)-u*q
            if w:F[j]=w
            else:F.pop(j,None)
        for j,q in p.items():
            w=z.get(j,0)+u*q
            if w:z[j]=w
            else:z.pop(j,None)
    return F,z
def xldegree(n,QQ,F,r):
    assert r>=2;G={}
    for z in combinations_with_replacement(range(n),r-2):
        shp=tuple(z.count(i) for i in range(n))
        for i,Q in enumerate(QQ):
            U=mult(Q,{shp:1});V,g=reducer(U,G)
            if not V:continue
            k=max(V);u=V[k]
            g[(i,shp)]=g.get((i,shp),0)-1
            G[k]=({e:w/u for e,w in V.items()},{e:-w/u for e,w in g.items()})
    return reducer(F,G)
O=[]
for rr in records:
 ids=rr['ids'];r=rr['goal'];W=[Matrix([terms[t][i] for t in ids]).T for i in range(3)]
 W=[v[list(v.T.rref()[1]),:] for v in W]
 for z in rr['checks']:
    if z['span']>=r or z.get('minor_size',2)!=2:continue
    m=z['mode'];A,B,C=[W[(m+j)%3] for j in range(3)]
    H=Matrix(z['span_basis']);L=H.nullspace()[0]
    S=[B*Matrix.diag(*A.row(i))*C.T for i in range(r)]
    u=symbols('a:'+str(r));Si=sum((x*M for x,M in zip(u,S)),start=zeros(B.rows,C.rows))
    T=[];E=[]
    for i,j in combinations(range(B.rows),2):
      for k,l in combinations(range(C.rows),2):
        q=Poly(Si[i,k]*Si[j,l]-Si[i,l]*Si[j,k],*u,domain='QQ')
        if not q.is_zero:
            g={e:Fraction(w) for e,w in q.terms()};T.append(g);E.append([i,j,k,l])
    F0={tuple(int(k==i) for k in range(r)):Fraction(w) for i,w in enumerate(L) if w}
    F1=F0
    for degree in range(2,a.max_power+1):
        F1=mult(F1,F0);scr,coeffs=xldegree(r,T,F1,degree)
        if not scr:break
    else:
        print(ids,'no direct power',flush=True);continue
    assert coeffs
    q={}
    for (i,e),v in coeffs.items():
        for f,w in mult(T[i],{e:v}).items():
            val=q.get(f,0)+w
            if val:q[f]=val
            else:q.pop(f,None)
    assert q==F1
    certificate=[dict(minor=E[i],monomial=e,coeff=str(v)) for (i,e),v in coeffs.items()]
    O.append(dict(ids=ids,mode=m,linear=[str(v) for v in L],power=degree,certificate=certificate))
    print(ids,'L',list(L),'power',degree,'terms',len(certificate),flush=True)
    Path(a.out).write_text(json.dumps(O,indent=2))
    break
