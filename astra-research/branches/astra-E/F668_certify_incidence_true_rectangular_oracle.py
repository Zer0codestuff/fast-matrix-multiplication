"""Exact rational bounding of current rectangular-MM exponent oracle, including ghost P1 comparator."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from F667_certify_incidence_slab_menu import A,D,bm,power,mid
# Menus use box widths, only action inclusion changes.
menu_A={k:v for k,v in A.items() if k in ('P0','P1','Seven','SevenMirror')}
menu_B={k:v for k,v in A.items() if k[0] in 'PS'}
def moments(ux, key, spec):
    k,p=spec
    pair=(0,0)
    for d,m in p.items():
        a,b,c=(power(n,q,scale=Q(1)) for n,q in zip(d,ux))
        v=bm(bm(a,b),c)
        pair=tuple(a+m*b for a,b in zip(pair,v))
    return pair
@lru_cache(None)
def hi(ux,k):
    return moments(ux,k,A[k])[1]
def scaling(T):
    P=Q(1)
    for u in zip(*T): P*=max(u)
    l,r=0,2**40
    while r-l>1:
        s=(l+r)//2
        t=Q(s,2**40)
        if 4*t**3*P<=(1-t)**2:l=s
        else:r=s
    return Q(l,2**40)
def cert(menu,cut):
    q0,q1=Q(0),Q(1)
    stack=[(((q1,q0,q0),(q0,q1,q0),(q0,q0,q1)),0)]
    accepted=Counter()
    depth,nodes=0,0
    while stack:
        T,k=stack.pop()
        nodes+=1
        depth=max(k,depth)
        radial=scaling(T)
        vertices=[tuple(radial*t for t in V) for V in T]
        ok=next((x for x,(d,p) in menu.items() if all(hi(U,x)<=cut**d*D for U in vertices)),None)
        if ok:
            accepted[ok]+=1
            continue
        assert k<20,(cut,T,k)
        Q0,H,I=T
        X,Y,Z=mid(Q0,H),mid(H,I),mid(I,Q0)
        stack += [((Q0,X,Z),k+1),((X,H,Y),k+1),((Z,Y,I),k+1),((X,Y,Z),k+1)]
    return dict(cut=str(cut),nodes=nodes,max_depth=depth,accept=dict(accepted))
if __name__=='__main__':
    # All 2-by-2-by-2 boxes, with admissible overlap *only* on hole triples.
    # Legend (chain bit positions listed in physical order):
    live=[(0,0,0),(0,0,1),(0,1,1),(1,1,1)]
    M={}
    for sup in product([(0,),(1,),(0,1)],repeat=3):
        m=sum(1<<l for l,t in enumerate(live) if all(x in S for x,S in zip(t,sup)))
        if m:M.setdefault(m,set()).add(tuple(map(len,sup)))
    M={k:[a for a in v if not any(a!=b and all(x>=y for x,y in zip(a,b)) for b in v)] for k,v in M.items()}
    def partitions(t):
        if not t:return [()]
        lowest=t&-t
        return [tuple(sorted([a,*S])) for m,v in M.items() if t&m==m and m&lowest for a in v for S in partitions(t^m)]
    ghosts=set(partitions(15))
    u=tuple(map(Q,('0.185','0.397','0.185')))
    assert sum(u)<=1 and (1-sum(u))**2<=4*u[0]*u[1]*u[2] # in actual dual oracle Q
    ghost_lower=min(moments(u,'g',(1,Counter(p)))[0] for p in ghosts)
    assert ghost_lower>Q(3518,1000)*D
    import json
    print(json.dumps(dict(rectangular_dual='sum(u)+2*sqrt(prod(u))>=1',
        one_bit_ghost_profiles=len(ghosts), exact_best_one_bit_at_least='3518/1000',
        attained_by_min_at_test_point_decimal=ghost_lower/D, dual_test_u=[str(v) for v in u],
        pure_box_one_bit_upper=cert({k:A[k] for k in ('P0','P1')},Q(3520,1000)),
        two_bit_upper=cert(menu_A,Q(3513,1000)),
        mixed_slab_upper=cert(menu_B,Q(3505,1000))),indent=2))
