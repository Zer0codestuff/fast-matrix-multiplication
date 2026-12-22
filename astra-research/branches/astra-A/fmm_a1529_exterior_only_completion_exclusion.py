"""Exact scalar-exterior completion obstruction over characteristic zero."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1522_completion_commutator_pilot import one

def main():
    T=exact();p=sp.Symbol('p');
    T[9,9,8]=1;T[8,9,9]=1;T[9,8,9]=p
    E=[];G=None
    for sk in range(22):
        T0={t:v.subs(p,1) if hasattr(v,'subs')else v for t,v in T.items()}
        r,Q=one(T0,45+sk,16)
        assert r>=9
        h,ref,u,v=Q;a,b=(h+1)%3,(h+2)%3
        M=[sp.zeros(10)for _ in range(10)]
        for t,z in T.items():M[t[h]][t[a],t[b]]=z
        U,X,Y=[sum((x*A for x,A in zip(f,M)),sp.zeros(10))for f in (ref,u,v)]
        J=U.adjugate(method='berkowitz').applyfunc(sp.expand)
        C=(X*J*Y-Y*J*X).applyfunc(sp.expand)
        r0,cols=C.subs(p,1).rref();rs=C[:,list(cols)].subs(p,1).T.rref()[1];assert len(rs)>=9
        for I,K in it.product(it.combinations(rs,9),it.combinations(cols,9)):
            f=sp.Poly(C.extract(I,K).det(method='domain-ge'),p,domain=sp.QQ)
            if not f:continue
            E.append(dict(reference=ref,u=u,v=v,axis=h,rows=I,cols=K,det=str(U.det()),minor=str(f.monic().as_expr()),factor=str(sp.factor(f.monic().as_expr()))))
            G=f.monic() if G is None else sp.gcd(G,f).monic()
            print(sk,E[-1]['factor'],'gcd',G.as_expr(),flush=True)
            if G.degree()<=1 and G.as_expr() in (p,1):break
        if G is not None and G.degree()<=1 and G.as_expr() in (p,1):break
    R=dict(equations=E,gcd=str(G.as_expr()),all_nonzero_excluded=G.as_expr() in (p,1))
    with Path('FMM-A1529-exterior-only-completion-exact-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
