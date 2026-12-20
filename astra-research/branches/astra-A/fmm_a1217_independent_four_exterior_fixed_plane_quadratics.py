"""Check the nine finite one-repeat exclusions by symbolic determinant identities."""
import itertools,json,math
from pathlib import Path
import sympy as sp
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
F=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
U=json.load(open('FMM-A1214-four-exterior-fixed-low-deficit-rows.json'))
R=json.load(open('FMM-A1215-fixed-three-row-rank2-cubic-certificates-all0.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
E=sp.Matrix(G['lattice_basis']).T
Q=list(map(rq,F['quotient_functionals']))
S=rq(A['S'])
out=[]
for k in range(len(R)):
    a=R[k];u=U['forced'][k]
    assert a['case']==k and u['plane']
    L=rq(a['constraint']);Y=rq(a['projection'])
    T=rq(u['plane'])
    assert L*S==Y*T
    D=rq(a['gauge']);n=D.cols
    q0=(L*D)[:,-3:]
    assert D.rank()==n and q0.rank()==3 and (L*D)[:,:-3]==sp.zeros(L.rows,n-3)
    assert (L*D).row_join(Y).rank()==3
    i=0
    for j,X in zip(u['I'],map(rq,u['rows'])):
        for t in range(X.rows):
            assert L[i,:].col_join(Q[j]).rank()==Q[j].rank()
            assert L[i,:]*S==X[t,:]
            i+=1
    assert i==5
    x=sp.symbols('q:'+str(n));s,t,u0=x[-3:]
    mat=(E*D*sp.Matrix(x)).reshape(15,11)
    pure=[sp.prod(j)for j in itertools.combinations_with_replacement((s,t,u0),3)]
    pure_set=set(pure)
    def first(md):
        return (md[0]in pure_set,tuple(sorted(i for i,v in enumerate(md[0].as_powers_dict().get(x[j],0)for j in range(n))for _ in range(v))))
    polys=[];used={}
    for v,cert in a['cert']:
        z=0
        for (I,J),beta in cert:
            ij=(tuple(I),tuple(J))
            if ij not in used:
                f=sp.expand(mat[I,J].det())
                P=sp.Poly(f,*x)
                terms=[(sp.prod(x[j]**int(e)for j,e in enumerate(jj)),int(c))for jj,c in P.terms()]
                fst=min(terms,key=first)[1]
                cont=math.gcd(*(c for j,c in terms))
                used[ij]=f/(cont if fst>0 else -cont)
            z+=sp.Rational(beta)*used[ij]
        want=sum(q*u for q,u in zip(v,pure))
        assert not sp.expand(z-want)
        polys.append(want)
    def coef(z):return [sp.Poly(z,s,t,u0).coeff_monomial(j)for j in pure]
    V=sp.Matrix([coef(u)for u in polys])
    z=sp.sympify(a['quadratic'][0]).subs(dict(zip(sp.symbols('s t u'),(s,t,u0))))
    assert z and sp.Poly(z,s,t,u0).total_degree()==2
    assert V.rank()==V.col_join(sp.Matrix([coef(z*j)for j in [s,t,u0]])).rank()
    out.append(dict(case=k,cuts=u['I'],verified_minors=len(used),quadratic=str(z)))
    print(out[-1],flush=True)
with Path('FMM-A1217-independent-four-exterior-fixed-plane-quadratics.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
