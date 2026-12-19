#!/usr/bin/env python3
"""Rank-one locus of a Strassen pairspan, over F2 and characteristic zero."""
from strassen_nested_seed49 import *
from fractions import Fraction
import sympy as sp

def col_rank1_binary(S,m):
    a,b=(m+1)%3,(m+2)%3
    C={(bitcode(t[a]),bitcode(t[b])) for t in S};assert len(C)==7
    M=lambda x,y:sum(y<<(4*j) for j in bits(x))
    B0=system_cols(M(x,y) for x,y in C);assert len(B0)==7
    Z={(x,y) for x in range(1,16) for y in range(1,16) if member(B0,M(x,y))}
    assert Z==C
    assert len({x for x,y in Z})==len({y for x,y in Z})==7
    return sorted(Z)

def col_rank1_Q(S,m):
    a,b=(m+1)%3,(m+2)%3
    C=[(t[a],t[b]) for t in S]
    coord=lambda x:tuple(Fraction(v,next(j for j in x if j)) for v in x)
    expected={(coord(x),coord(y)) for x,y in C}
    assert len(expected)==7 and len({x for x,y in expected})==len({y for x,y in expected})==7
    B=sp.Matrix([[a*b for a in x for b in y] for x,y in C]);assert B.rank()==7
    K=B.nullspace();assert len(K)==9
    rec=[]
    r=[]
    for i,j in product(range(4),repeat=2):
        V=tuple(sp.symbols(f'a{i+1}:4') if i<3 else ())+tuple(sp.symbols(f'b{j+1}:4') if j<3 else ())
        A=[0]*i+[1]+list(V[:3-i]);B0=[0]*j+[1]+list(V[3-i:]);assert len(A)==len(B0)==4
        lhs=[x*y for x in A for y in B0]
        F=[sum(k[t]*x for t,x in enumerate(lhs)) for k in K]
        G=sp.groebner(F,*V,domain=sp.QQ) if V else None
        w={(x,y) for x,y in expected if next(k for k,a in enumerate(x) if a)==i and next(k for k,b in enumerate(y) if b)==j}
        if not V:
            z={(tuple(A),tuple(B0))} if not any(F) else set()
            assert z==w
            rec.append({'pivots':[i,j],'basis':['1'] if any(F) else [],'points':len(z)});continue
        polys=list(G)
        if polys==[sp.Integer(1)]:
            assert not w
            rec.append({'pivots':[i,j],'basis':['1'],'points':0});continue
        assert G.is_zero_dimensional
        sol=sp.solve_poly_system(polys,*V)
        assert sol is not None
        Z=set()
        for x in sol:
            D=dict(zip(V,x))
            Z.add((tuple(Fraction(sp.sympify(v).subs(D)) for v in A),tuple(Fraction(sp.sympify(v).subs(D)) for v in B0)))
        assert Z==w
        rec.append({'pivots':[i,j],'basis':list(map(str,polys)),'points':len(Z)})
    assert sum(d['points'] for d in rec)==7
    return rec

if __name__=='__main__':
    out=[]
    for m in range(3):
        F=col_rank1_binary(F0,m)
        Q=col_rank1_Q(F0,m)
        out.append({'mode':m,'rank_one_binary':F,'Q_projective_charts':Q})
        print(m,len(F),sum(d['points'] for d in Q),'char0 chart counts',[(d['pivots'],d['points']) for d in Q if d['points']],flush=True)
    (H/'strassen_nested_pairspace_symbolic.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
