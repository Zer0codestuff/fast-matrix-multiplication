"""Count a uniform arithmetic implementation of exact physical-shift pullback."""
from pathlib import Path
from collections import Counter
from itertools import product
import json,sys
from sympy import Symbol, expand, sympify

HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from certify_B1_postmerge_symbolic import setup_B,gauge
from certify_B60_physical_shift import oracle
from five_cut_symbolic import m as M, K, vs, one, zero,row_options

m,d,r=Symbol('m'),Symbol('d'),Symbol('r')
def tt(T):return T[0],tuple(T[1]),T[2]
def orbit(*V):
    A={}
    return tuple((a,v if v<6 else A.setdefault(v,6+len(A))) for a,v in V)
def role(q):return len(vs(*q[1]))
def count(k):return (1 if k==0 else m if k==1 else m*(m-1))
def vec_cost_of_shift(values):
    A={abs(x) if x in (one,-one) else min((str(x),str(-x))) for x in values if x and x not in (one,-one)}
    return len(A)
def const_cache(V):
    R={min(tuple(map(str,w)),tuple(str(-q) for q in w)) for w in V if any(w)}
    n=0
    for q in R:
        U=[K.from_expr(sympify(x)) for x in q];U=[x for x in U if x]
        n+=sum(w not in (one,-one) for w in U)+len(U)-1
    return n

def projcost(dsc):
    res={tt(t):K.from_expr(sympify(q)) for t,q in dsc['residuals']}
    L={tuple(tuple(a) for a in t):K.from_expr(sympify(w)) for t,w in dsc['physical_orbits']}
    return res,L
def pp(n):return str(expand(n))
def main(auxiliary=True,cost_priority=False):
    D={q['mode']:q for q in json.load(open(HERE/('B60-E-PHYSICAL-SHIFT-QM'+('-cost-priority' if cost_priority else '')+'.json')))}
    O={j:(L,Z) for j,L,Z in oracle()};C=setup_B()
    role_drop=[{(0,0)},set(),{(0,2)}]
    coords=lambda p:[q for q in row_options(p,5) if q not in role_drop[p]]+list(product(range(2),(6,7)))
    hist={};residual={};total=0
    for j in (1,2):
        piv,q0=O[j];R,X=projcost(D[j]);A={}
        V=list(product(coords(j),coords((j+1)%3)))
        V=sorted(set(orbit(u,v) for u,v in V))
        for t in piv:
            W={q:C(j,t,*q) for q in V};A[t]={z:w for z,w in W.items() if w}
        ns=sum(count(len(vs(u[1],v[1]))) for u,v in X)
        cs=vec_cost_of_shift(list(X.values()))
        pivot_n=[sum(count(len(vs(u[1],v[1]))) for u,v in U) for U in A.values()]
        pivot_c=[vec_cost_of_shift(list(U.values())) for U in A.values()]
        # B and C both retain the same raw B60 gauge. For B use the physical
        # input translation explicitly. For C use its adjoint low-rank
        # correction, so the existing deferred t-weight plan is untouched.
        if j==1:
            raw={t:(R.get(t,zero),*q0.get(t,(zero,zero,zero))[1:]) for t in (set(R)|set(q0))-set(piv)}
            active={t:q for t,q in raw.items() if any(q)}
            fixed_arc={t for t,q in active.items() if t[0] in ('triangle','triangle_cube') and role(t)==1}
            patch=sum(1 if t in fixed_arc else count(role(t)) for t in active)
            cache=const_cache(active.values())
            # The shifted B map already computes the other two pivot
            # forms. Recover each original as P_i(b+x P0)-P_i(x)P0.
            p_eval=[sum((K.from_expr(count(len(vs(u[1],v[1]))))*q*X.get((u,v),zero)
                         for (u,v),q in A[t].items()),zero) for t in piv[1:]]
            recover=sum(bool(v) for v in p_eval)+vec_cost_of_shift(p_eval)
            p_cost=pivot_n[0]-1+pivot_c[0]+recover
            cost=ns+cs+p_cost+patch+cache
            desc=dict(physical_shift_ops=pp(ns+cs),separate_pivot_ops=pp(p_cost),
                      two_shifted_pivot_overlaps=list(map(str,p_eval)),residual_ops=pp(patch+cache),
                      fixed_arc_spliced=len(fixed_arc),residual_orbits_by_degree=dict(Counter(role(t) for t in active)))
        else:
            assert len(pivot_n)==1
            r0=sum(count(role(t)) for t in R);wc=vec_cost_of_shift([q*gauge(t) for t,q in R.items()])
            if auxiliary:
                # A spare independent C input z supplies +r_i z. Its adjoint
                # is the residual scalar returned alongside *unshifted* u.
                fixed={t for t in R if role(t)==1 and t[0] in ('triangle','triangle_cube')}
                synthetic={t for t in R if -1 in t[1] and t[0] in ('triangle','triangle_cube')}
                a_cost=sum(1 if t in fixed else count(role(t)) for t in R)+vec_cost_of_shift(list(R.values()))
                s_cost=len(synthetic) # new fixed-arc stops or degree-zero term-local stops
                cost=ns-1+cs+a_cost+s_cost+1+pivot_n[0]+pivot_c[0]
                desc=dict(dot_old_adjoint_ops=pp(ns-1+cs),auxiliary_coordinate_ops=pp(a_cost),
                          auxiliary_fixed_arc_orbits=len(fixed),synthetic_extra_frontier=s_cost,
                          rank_one_output_ops=pp(pivot_n[0]+pivot_c[0]),sum_two_dots=1)
            else:
                cost=ns-1+cs+r0-1+wc+1+pivot_n[0]+pivot_c[0]
                desc=dict(dot_old_adjoint_ops=pp(ns-1+cs),weighted_rank_lane_dot_ops=pp(r0-1+wc),
                          rank_one_output_ops=pp(pivot_n[0]+pivot_c[0]),sum_two_dots=1)
        total+=cost
        hist[j]=dict(**{str(t):pp(n) for t,n in zip(piv,pivot_n)},phase_ops=pp(cost),**desc)
    # It is valid to keep B60's old transpose cost on four unused lanes
    # (setting them to zero); no unconditional savings assumption here.
    base=7*(r+4)-d**3+42*d**2+881*d-65
    Q=dict(d_min=13,auxiliary=auxiliary,rank='R_LITA(2d)-60d-7',additional_linear=pp(total),
           uniform_linear=pp(base+total.subs(m,d-6)),phase_ledgers=hist)
    (HERE/('B60-E-PHYSICAL-UNIFORM-COST'+('-AUX' if auxiliary else '')+('-cost-priority' if cost_priority else '')+'.json')).write_text(json.dumps(Q,indent=2)+'\n')
    print(json.dumps(Q,indent=2),flush=True)

if __name__=='__main__':main('--no-auxiliary' not in sys.argv,'--cost-priority' in sys.argv)
