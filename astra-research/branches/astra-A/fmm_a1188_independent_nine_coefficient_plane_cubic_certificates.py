"""Check the nine finite one-repeat exclusions by symbolic determinant identities."""
import itertools,json,math
from pathlib import Path
import sympy as sp
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
F=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
U=json.load(open('FMM-A1184-three-external-finite-coefficient-plane-atlas.json'))
R=json.load(open('FMM-A1185-three-exterior-finite-cubics-all0.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
E=sp.Matrix(G['lattice_basis']).T
Q=list(map(rq,F['quotient_functionals']))
S=rq(A['S'])
out=[]
for k in range(1,10):
    a=R[k];u=U['finite'][k]
    assert a['case']==k and u['source']=='one-repeat'
    L=rq(a['constraint']);Y=rq(a['projection'])
    T=rq(u['W'])
    assert L*S==Y*T
    D=rq(a['gauge']);n=D.cols
    q0=(L*D)[:,-2:]
    assert D.rank()==21 and q0.rank()==2 and (L*D)[:,:-2]==sp.zeros(L.rows,n-2)
    assert (L*D).row_join(Y).rank()==2
    i=0
    for j,X in zip(u['cuts'],map(rq,u['rows'])):
        for t in range(X.rows):
            assert L[i,:].col_join(Q[j]).rank()==Q[j].rank()
            assert L[i,:]*S==X[t,:]
            i+=1
    assert i==4
    x=sp.symbols('q:'+str(n));s,t=x[-2:]
    mat=(E*D*sp.Matrix(x)).reshape(15,11)
    pure=[s**3,s*s*t,s*t*t,t**3]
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
    gcd=sp.factor(sp.gcd_list(polys))
    assert gcd==t
    out.append(dict(case=k,cuts=u['cuts'],verified_minors=len(used),gcd=str(gcd)))
    print(out[-1],flush=True)
with Path('FMM-A1188-independent-nine-one-repeat-cubic-certificates.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
