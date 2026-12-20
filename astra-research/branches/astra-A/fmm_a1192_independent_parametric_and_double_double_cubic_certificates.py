"""Recompute the symbolic identities used on the two parametric strata and (2,2)."""
import itertools,json,math
from pathlib import Path
import sympy as sp
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
F=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
U=json.load(open('FMM-A1184-three-external-finite-coefficient-plane-atlas.json'))
R=json.load(open('FMM-A1187-param-three-exterior-quaternary-cubics-both.json'))
R+=json.load(open('FMM-A1189-double-double-ternary-cubics-base.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
E=sp.Matrix(G['lattice_basis']).T
Q=list(map(rq,F['quotient_functionals']))
S=rq(A['S'])
W=[q*S for q in Q]
c=rq(A['triples'][0][-1]);D9=rq(A['pairs'][0][-1])
d0=next(D9[t,:]for t in range(D9.rows)if D9[t,:].col_join(c).rank()==2)
tot=[]
for k,a in enumerate(R):
    m0=4 if k<2 else 3
    L=rq(a['constraint']);Y=rq(a['projection'])
    i0,j0=(9,10) if k!=1 else (10,9)
    assert L*S==sp.Matrix.vstack(c,d0,c,d0,c)
    for j,i in enumerate((i0,i0,j0,j0,11)):
        assert L[j,:].col_join(Q[i]).rank()==Q[i].rank()
    D=rq(a['gauge']); n=D.cols
    assert D.rank()==22-(k==2)
    assert L*D==sp.zeros(Y.rows,n-m0).row_join(Y)
    x=sp.symbols('p:'+str(n))
    if m0==4:s,t,u,v=x[-m0:]
    else:s,t,u=x[-m0:]
    mat=(E*D*sp.Matrix(x)).reshape(15,11)
    pure=[sp.prod(j)for j in itertools.combinations_with_replacement(x[-m0:],3)]
    def first(md):
        return (md[0]in pure,tuple(sorted(i for i,v in enumerate(md[0].as_powers_dict().get(x[j],0)for j in range(n))for _ in range(v))))
    polys=[];used={}
    for q,cert in a['cert']:
        z=0
        for (I,J),beta in cert:
            ij=(tuple(I),tuple(J))
            if ij not in used:
                f=sp.expand(mat[I,J].det())
                PP=sp.Poly(f,*x)
                terms=[(sp.prod(x[j]**int(e)for j,e in enumerate(jj)),int(c))for jj,c in PP.terms()]
                fst=min(terms,key=first)[1]
                cont=math.gcd(*(c for j,c in terms))
                used[ij]=f/(cont if fst>0 else -cont)
            z+=sp.Rational(beta)*used[ij]
        want=sum(q*u for q,u in zip(q,pure))
        assert not sp.expand(z-want)
        polys.append(want)
    forms=[s*s*u,s*s*v] if m0==4 else [s*s*u,s*t*u,t*t*u]
    def coef(z):return [sp.Poly(z,*x[-m0:]).coeff_monomial(j)for j in pure]
    M=sp.Matrix([coef(q)for q in polys])
    assert M.rank()==M.col_join(sp.Matrix([coef(q)for q in forms])).rank()
    a0=dict(case=k,gauge_dimension=n,verified_minors=len(used),wanted=list(map(str,forms)))
    print(a0,flush=True);tot.append(a0)
with Path('FMM-A1192-independent-parametric-and-double-double-verification.json').open('x')as file:
    json.dump(tot,file,separators=(',',':'));file.write('\n')
