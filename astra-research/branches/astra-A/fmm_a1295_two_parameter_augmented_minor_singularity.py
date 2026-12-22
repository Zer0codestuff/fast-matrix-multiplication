"""Find new isolated rational joint endpoints by singularities of an augmented minor."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,random,json,sys
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs,test
from fmm_a1280_joint_singular_endpoint_target_rank import coordinates,calc
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
import fmm_a1237_portal_native_shears as m
x,y=sp.symbols('x y')
def det(M):
    D=DomainMatrix.from_Matrix(sp.Matrix(M));return sp.Poly(D.domain.to_sympy(D.det()),x,y,domain=sp.QQ)
def roots2(A,B):
    if A.is_zero or B.is_zero:return set()
    R=sp.resultant(A.as_expr(),B.as_expr(),y)
    if not R:return set()
    R=sp.Poly(R,x,domain=sp.QQ);out=set()
    for a in sp.ground_roots(R,x):
        C=sp.Poly(A.as_expr().subs(x,a),y,domain=sp.QQ);D=sp.Poly(B.as_expr().subs(x,a),y,domain=sp.QQ)
        E=C.gcd(D)
        if E.is_zero:continue
        for b in sp.ground_roots(E,y):out.add((Q(a),Q(b)))
    return out
def special(P,M):
    L=P.factor_list()[1];C=set();counts=co.Counter()
    for (F,a),(G,b)in it.combinations(L,2):
        C|=roots2(F,G)
    for k,(F,a) in enumerate(L):
        if F.total_degree()>1:
            G=F.diff(x) if not F.diff(x).is_zero else F.diff(y)
            C|={(u,v)for u,v in roots2(F,G)if not F.diff(x).eval({x:u,y:v})and not F.diff(y).eval({x:u,y:v})}
        if a>1:
            r=len(M);w=None
            for i,j in [(0,0),(r-1,r-1),(0,r-1),(r-1,0)]:
                Q0=det([[M[k][l]for l in range(r)if l!=j]for k in range(r)if k!=i])
                if not Q0.rem(F).is_zero:w=Q0;break
            if w is not None:
                C|=roots2(F,w)
            else:
                counts['repeated_unresolved']+=1
                for a0 in (-2,-1,Q(-1,2),0,Q(1,2),1,2):
                    T=sp.Poly(F.as_expr().subs(x,a0),y,domain=sp.QQ)
                    if T.is_zero:
                        C.update((Q(a0),Q(v))for v in (-1,0,1))
                    else:C.update((Q(a0),Q(v))for v in sp.ground_roots(T,y))
    return C,counts
def tuplecols(S,g,h,X,decompose):
    Z=co.defaultdict(dict)
    for k,c in X.items():
        i,j=divmod(k,108)
        if j//36==g:Z[i][j%36]=c
    A={}
    for i,V in Z.items():
        E,C=decompose(outer(V,S[i][h]));A[i]=(C,E)
    return A
def polyminor(X,Y,T,K):
    I=set(K);V=[{i:v for i,v in B.items()if i in I}for B in T]
    C=[{k:Q(1)}for k in K]+V
    J=[i for i in range(len(C))if i not in {max(R)for R in dependencies(C)[1]}]
    rows=list(pivots(C[i]for i in J))
    n=len(rows);assert n==len(J)
    r=len(K);D=[]
    for k in rows:
        L=[]
        for j in J:
            c=C[j].get(k,0)
            if j<r:
                u=K[j]
                a=X.get(u,({},{}))[0].get(k,0);b=Y.get(u,({},{}))[0].get(k,0)
                c=sp.Rational(c)+sp.Rational(a)*x+sp.Rational(b)*y
            L.append(c)
        D.append(L)
    return D
def exactpoint(x,y,A,B,T):
    K=co.defaultdict(lambda:({},{}))
    for D,c in [(A,x),(B,y)]:
        for i,(V,L)in D.items():
            m.add(K[i][0],V,c);m.add(K[i][1],L,c)
    ids=sorted(i for i,(V,L)in K.items() if V or L)
    X,Y=calc(ids,K,T,None)
    return len(ids)-len(dependencies(X+Y)[0])
def main():
    q=int(sys.argv[1])if len(sys.argv)>1 else -1
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json' if q==-1 else 'FMM-A1292-portfolio-new-seed-jacobians-result.json').read_text())[max(q,0)]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    result=[];rng=random.Random(1295)
    for h,g in it.permutations(range(3),2):
        U=dirs(S,K,h,g);D0=coordinates(S,g,h)
        b=3-h-g;T=[{i:F[b][v]for i,F in enumerate(S)if v in F[b]}for v in range(36)]
        V=[tuplecols(S,g,h,X,D0)for X in U]
        pairs=[(i,j)for i,j in it.combinations(range(len(V)),2)if len(V[i].keys()|V[j].keys())<=14 and not (len(V[i])==len(V[j])==1)]
        rng.shuffle(pairs);pairs=pairs[:100]
        C=co.Counter();cand=[]
        for i,j in pairs:
            A,B=V[i],V[j];ids=sorted(A.keys()|B.keys())
            D=polyminor(A,B,T,ids);P=det(D)
            assert not P.is_zero and P.eval({x:0,y:0})
            C['tested']+=1
            if P.total_degree()<2:continue
            R,Z=special(P,D);C.update(Z);C['special_points']+=len(R)
            for x0,y0 in sorted(R):
                if not x0 or not y0:continue
                save=exactpoint(x0,y0,A,B,T);C[f'save_{save}']+=1
                if save>0:
                    E=dict(axis=h,varied=g,directions=[i,j],params=list(map(str,(x0,y0))),save=save,minor=str(P.as_expr()))
                    cand.append(E);print('exact positive slack',q,E,flush=True)
                    X={};m.add(X,U[i],x0);m.add(X,U[j],y0)
                    d,r,z=test(S,X,h,g,Q(1))
                    assert d-r==save
                    if z:
                        S1,W=z
                        m.dump_tape(f'A1236/bivariate-{q}-{h}-{g}-{i}-{j}-exact-{len(S1)}.json',S1,E.copy())
                        if len(S1)<=152:raise SystemExit('verified 152 or below')
        print(q,h,g,dict(C),'candidates',len(cand),flush=True)
        result.append(dict(fixed=h,varied=g,counts=dict(C),candidates=cand))
    with Path(f'FMM-A1295-bivariate-augmented-minor-seed-{q}-result.json').open('x')as file:json.dump(result,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
