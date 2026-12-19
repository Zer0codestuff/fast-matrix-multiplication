#!/usr/bin/env python3
"""Check catalytic witnesses against literal tensor-product trace supports."""
from collections import Counter
import json
from itertools import product
from transport import transport,verify_construction


def times(A,B):
    return [(a*c,b*d)for a,b in A for c,d in B]


def factorized_check(S,T,C,E):
    """Expand actual source to target variables with separate T and C labels."""
    ss=times(S,C);tt=times(T,C)
    offsets=[0]*len(tt);observed=Counter()
    for i,((a,b),row) in enumerate(zip(ss,E)):
        positions=[]
        for j,(count,(u,v)) in enumerate(zip(row,tt)):
            for h in range(count):
                off=offsets[j];offsets[j]+=a
                positions.extend((j,off,k) for k in range(v))
        assert len(positions)==b
        for x,y,z in product(range(a),range(b),range(b)):
            j,off,b1=positions[y];jj,off2,b2=positions[z]
            if j!=jj or off!=off2:continue
            t,c=divmod(j,len(C)); ac,bc=C[c]
            i1,i2=divmod(off+x,ac);j1,j2=divmod(b1,bc);k1,k2=divmod(b2,bc)
            observed[(((t,i1,j1),(c,i2,j2)),((t,j1,k1),(c,j2,k2)),
                      ((t,k1,i1),(c,k2,i2)))]+=1
    expected=Counter()
    for t,(ut,vt) in enumerate(T):
        for c,(uc,vc) in enumerate(C):
            for i,j,k,e,f,g in product(range(ut),range(vt),range(vt),range(uc),range(vc),range(vc)):
                expected[(((t,i,j),(c,e,f)),((t,j,k),(c,f,g)),((t,k,i),(c,g,e)))]+=1
    assert observed==expected and max(observed.values())==1
    return len(expected)


def run():
    S=[(1,4),(2,4)];T=[(2,3),(3,2)];C=[(1,1),(1,2)]
    E=((0,0,0,1),(2,0,1,0),(0,0,0,1),(0,1,1,0))
    assert transport(S,T)["matrix"] is None
    assert transport(times(S,C),times(T,C))["matrix"]==E
    n=factorized_check(S,T,C,E)
    # Eight independent 4x4 products: group 4,1,3 rows by large-resource use.
    S2=[(4,4)]*8;T2=[(16,3),(40,2)];C2=[(2,2),(4,4)]
    small=(0,0,0,1)
    E2=tuple(row for large in [(0,1,1,0)]*4+[(2,0,1,0)]+[(0,0,0,2)]*3
             for row in (small,large))
    assert transport(S2,T2)["matrix"] is None
    n2=factorized_check(S2,T2,C2,E2)
    assert n2==verify_construction(times(S2,C2),times(T2,C2),E2)
    assert all(transport(times(S2,[(n,n)]),times(T2,[(n,n)]))["matrix"] is None
               for n in range(1,12))
    assert transport(times(S2,[(2,2),(3,3)]),times(T2,[(2,2),(3,3)]))["matrix"] is None
    # Nine-source solution: first 4 give four rows each at width 3
    # (one source width coordinate unused); last 5 give two width-2 blocks.
    free=Counter()
    for s in range(9):
        tar=0 if s<4 else 1;v=(3,2)[tar]
        for i,j,k in product(range(4),repeat=3):
            block=j//v
            if (s<4 and block) or j//v!=k//v or (s<4 and k>=3):continue
            r=4*s+i if s<4 else (s-4)*8+block*4+i
            free[((tar,r,j%v),(tar,j%v,k%v),(tar,k%v,r))]+=1
    expected=Counter(((s,i,j),(s,j,k),(s,k,i))for s,(u,v) in enumerate(T2)
                     for i,j,k in product(range(u),range(v),range(v)))
    assert free==expected
    return dict(small=dict(source=S,target=T,catalyst=C,matrix=E,trace_terms=n),
       square_resources=dict(source=S2,target=T2,catalyst=C2,
         unassisted_exact_and_border_cost_in_MM4=9,
         nine_product_upper_bound_trace_terms=len(free),
         catalytic_transport_matrix=E2,verified_factorized_trace_terms=n2))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
