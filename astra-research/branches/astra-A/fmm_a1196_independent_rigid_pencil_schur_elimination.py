"""Independent triangular eliminator: divide only by units s^i t^j or rationals."""
import itertools,json
from pathlib import Path
import sympy as sp
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
A=json.load(open('FMM-A1191-double-double-rigid-pencil-cubics-base.json'))[0]
B=json.load(open('FMM-A1193-rigid-pencil-binary-and-signed-p0.json'))
F=json.load(open('FMM-A1195-exact-rigid-pencil-rank2-slopes.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
E=sp.Matrix(G['lattice_basis']).T
P=E*rq(A['gauge'])[:,:-1]
Q=sp.Matrix(B['matrix_basis']).T
R=P.gauss_jordan_solve(Q)[0]
assert R.rows==R.cols==18 and R.det()
assert R[-2:,:]==rq(B['physical_projection'])
x=sp.symbols('a b c d e f g h i j k l m n o p s t')
s,t=x[-2:];vs=x[:-2]
Y=(Q*sp.Matrix(x)).reshape(15,11)
def Schur(M,I,J):
    P=M[I,J]
    return [sp.expand(y)for y in M*P.det()-M[:,J]*P.adjugate()*M[I,:]if sp.expand(y)]
def Laurent_unit(v):
    c=sp.Poly(v,s,t)
    return len(c.terms())==1
def tri(Eqs,base):
    active=list(vs);history=[]
    while Eqs:
        cand=[]
        for j,z in enumerate(Eqs):
            num=sp.fraction(sp.cancel(z))[0]
            Q=sp.Poly(num,*active)
            if Q.total_degree()!=1:continue
            for u in active:
                a=Q.coeff_monomial(u)
                if a and Laurent_unit(a):
                    cand.append((len(Q.terms()),j,u,a,num))
        if not cand:break
        _,j,u,a,z=min(cand,key=lambda q:(q[0],q[1],str(q[2])))
        v=sp.cancel(-z.subs(u,0)/a)
        assert not(v.free_symbols - set(active)-{s,t})
        Eqs=[sp.cancel(z.subs(u,v))for z in Eqs]
        Eqs=list(dict.fromkeys(z for z in Eqs if z))
        active.remove(u);history.append((u,v))
    F={}
    for u,v in reversed(history):F[u]=sp.cancel(v.subs(F))
    print(base,'steps',len(history),'open',len(Eqs),'free',active,flush=True)
    return F,active,Eqs,history
cases=[]
for tag,M,I,J in [
    ('mixed',Y,[3,4],[10,2]),
    ('s-only',Y.subs({s:1,t:0}).col_join(Y.subs({s:1,t:0})[6,:]-Y.subs({s:1,t:0})[10,:]),[3,15],[10,4]),
    ('t-only',Y.subs({s:0,t:1}),[4,7],[2,7])]:
    Z,free,eq,hist=tri(Schur(M,I,J),tag)
    if tag=="mixed":
        m,n=x[12:14]
        r=(m-n)*(m+t); p0=-m*(m-n)+s*t
        assert set(eq)==set([sp.expand(s*r),sp.expand(-s*r),sp.expand(s*p0),sp.expand(-s*p0)])
        # (r+p0)/t = m-n+s; back-substitute to p0 and divide by s.
        assert sp.expand((r+p0)/t-(m-n+s))==0
        assert sp.expand(p0.subs(n,m+s)-s*(m+t))==0
        Z={k:sp.cancel(v.subs({m:-t,n:s-t}))for k,v in Z.items()}
        Z.update({m:-t,n:s-t});hist.extend([(n,m+s),(m,-t)])
        free=[];eq=[]


    if tag=="s-only":
        m,n=x[12:14]; r=m*(m-n); p0=m*(m-n+1)
        assert set(eq)==set([sp.expand(r),sp.expand(-r),sp.expand(p0),sp.expand(-p0)])
        assert sp.expand(p0-r)==m
        Z={k:sp.cancel(v.subs(m,0))for k,v in Z.items()}
        Z[m]=0;hist.append((m,0));free.remove(m);eq=[]

    if tag=="t-only":
        m,n=x[12:14]; r=m*(m-n); p0=(m+1)*(m-n)
        assert set(eq)==set([sp.expand(r),sp.expand(-r),sp.expand(p0),sp.expand(-p0)])
        assert sp.expand(p0-r)==m-n
        Z={k:sp.cancel(v.subs(n,m))for k,v in Z.items()}
        Z[n]=m;hist.append((n,m));free.remove(n);eq=[]

    if eq: print("REMAINDERS",[sp.factor(j)for j in eq],flush=True)

    assert not eq
    if tag=='mixed':
        assert not free
        assert all(sp.simplify(Z[z]-sp.sympify(v))==0 for z0,v in F['mixed'].items() for z in [sp.Symbol(z0)])
    else:
        oo=F['t_is_zero' if tag=='s-only'else 's_is_zero']
        u=[sp.sympify(z)for z in oo]
        assert all(not sp.expand(q.subs(Z))for q in u)
        V=sp.linsolve(u,vs);T=sp.Matrix(next(iter(V)))
        assert all(not sp.expand((z-v).subs(dict(zip(vs,T))))for z,v in Z.items())
    cases.append(dict(tag=tag,elimination=[[str(u),str(v)]for u,v in hist],final={str(u):str(v)for u,v in Z.items()},free=list(map(str,free))))
with Path('FMM-A1196-independent-rigid-pencil-schur-elimination.json').open('x')as file:
    json.dump(cases,file,indent=2);file.write('\n')
