"""Independently count C26 orbit deaths/pencil pivots and compare prior capped Q/Z bounds."""
from pathlib import Path
from collections import Counter
import json
from sympy import symbols, sympify, Poly, QQ, factor, expand
import audit_E_scope as A
D=Path(__file__).resolve().parent
C=D.parent/'astra-C'
m=symbols('m');t=symbols('λ')
R=lambda n:(n**3+9*n*n+17*n+12)/3
rank=lambda n:(n**3+9*n*n+17*n+12)//3
T=[(2*d-6,2*d,2*d) for d in range(13,33)]

def tuples(x):return tuple(tuples(t) if isinstance(t,list) else t for t in x)

def factor_check(expression):
    u,v=sympify(expression).cancel().as_numer_denom()
    for f in (u,v):
        K=Poly(f,m,domain=QQ)
        assert not K.is_zero
        # All irreducible factors have nonnegative coefficients and nonzero
        # constant after shift m=5+s, or are explicitly root-checked.
        for G,e in K.factor_list()[1]:
            P=Poly(G.monic().as_expr().subs(m,m+5),m,domain=QQ)
            assert all(c>=0 for c in P.all_coeffs()) and P.TC()>0, (f,G)
    return str(factor(sympify(expression)))

def proof():
    J=json.loads((C/'C-FMM-26-symbolic-six-k3.json').read_text())
    deaths=J['deaths'];K={tuples(x):[ax,s] for x,ax,s in deaths}
    assert len(K)==len(deaths)
    raw_orbit_class_counts={"triangle_or_cube":[560,336,56,4],"edge":[354,144,12,0],"boundary":[156,26,0,0],"center":[10,0,0,0]}
    assert sum(sum(x) for x in raw_orbit_class_counts.values())==1658==J["raw_orbits"]
    n=2*(m+6)
    count=Counter()
    for (z,ids,slot),(ax,s) in K.items():
        assert ax in (0,2)
        r=len({i for i in ids if i.startswith('v')});assert r in (0,1)
        assert sympify(s)==(1 if r==0 else m)
        count[r]+=1
    assert count=={0:325,1:48}
    assert expand(R(n)-sum(v*m**u for u,v in count.items())-sympify(J['raw_rank_in_Qm']))==0
    dets=[factor_check(v) for v in J['delta0']+J['delta1']]
    P=json.loads((C/'C-FMM-26-symbolic-pencils-k3.json').read_text())
    assert len(P)==3 and {p['site'] for p in P}=={0,2,3}
    pts=[('boundary',('f'+str(p['site']),),(k,)) for p in P for k in (14,16,15,23,0)]
    assert len(set(pts))==15 and not set(pts)&set(K)
    for p in P:
        p['chart_factored_AUDIT']=[factor_check(v) for v in p['chart_pivots']+[p['det_regular_slice']]]
        assert p['dim']==[2,4,4]
        assert expand(sympify(p['det_pencil']).subs(t,p['regular_parameter'])-sympify(p['det_regular_slice'])).cancel()==0
        # Independently infer normalized spectrum (including multiplicities) from det((A+alpha B)+s B).
        a=p['regular_parameter'];z=m
        roots=Poly(sympify(p['det_pencil']).subs(t,t+a),t,domain=QQ.frac_field(z)).ground_roots()
        eigen={str(-1/l):r for l,r in roots.items()}
        eigen['0']=4-sum(eigen.values())
        assert eigen==p['eigenvalues']
        assert len(set(p['squarefree_annihilator']))==3
        assert set(p['squarefree_annihilator'])==set(eigen)
    return dict(raw_orbits=J['raw_orbits'],raw_orbit_class_counts=raw_orbit_class_counts,dead_distinct_orbits=dict(count),distinct_live_pencil_inputs=len(pts),
        block_dets=dets, pencil_checks=P,rank_bound='R(2d)-48d-40 for d>=11',
        independent_scope='count, exact rational determinant factors, spectrum from pencil determinant; squarefree annihilation is from C certificate.')

def scope():
    U=A.run(64,'Q/Z',True,False,T)
    V=A.run(64,'Q/Z',True,True,T)
    for d in range(13,65):
        n=2*d
        for s,q in [((n-5,n,n),39*d+18),((n-6,n,n),43*d+34),((n-5,n-1,n),48*d+4),
                    ((n-7,n,n),46*d+73),((n-8,n,n),49*d+118)]:
            if min(s)>0:A.put('E11–E20-verified-Q',s,rank(n)-q)
    W=A.run(64,'Q/Z',True,True,T)
    Y=A.run(64,'permissive',True,True,T)
    C17=json.loads((C/'C-FMM-17-final-summary.json').read_text())
    for f,x in C17['certificates'].items():
        A.put('C17-verified-Q',f.split('x'),x['new'])
    A.put('C25-verified-Q',(22,28,28),9121)
    Z=A.run(64,'Q/Z',True,True,T)
    return [dict(d=d,shape=sh,C26=rank(2*d)-48*d-40,
                 E_A0=rank(2*d)-43*d-34,
                 external_QZ=U['result']['x'.join(map(str,sh))]['rank'],
                 prior_local_QZ=V['result']['x'.join(map(str,sh))]['rank'],
                 prior_with_E_QZ=W['result']['x'.join(map(str,sh))]['rank'],
                 prior_with_E_permissive=Y['result']['x'.join(map(str,sh))]['rank'],
                 prior_with_E_C17_C25_QZ=Z['result']['x'.join(map(str,sh))]['rank']) for d,sh in zip(range(13,33),T)]

if __name__=='__main__':
    Q=proof();print('proof',Q,flush=True)
    S=scope()
    for r in S:print(r,flush=True)
    out=dict(proof=Q,scope=S)
    (D/'audit_C26_parametric_scope_result.json').write_text(json.dumps(out,indent=2)+'\n')
