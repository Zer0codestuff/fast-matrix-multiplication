from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from F668_certify_incidence_true_rectangular_oracle import scaling
from F667_certify_incidence_slab_menu import D,mid,power
import json
cut=Q(449,200)
@lru_cache(None)
def hi(u):
    x,y,z=[power(2,t,scale=Q(1))[1] for t in u] # outward upper for 2*2^(-u)
    return (cut*z+x,cut*D+D+y,cut*D+D+x)
S=[(((Q(1),Q(0),Q(0)),(Q(0),Q(1),Q(0)),(Q(0),Q(0),Q(1))),0)]
N,d=0,0
counts=Counter()
while S:
    T,k=S.pop()
    ll=scaling(T)
    U=tuple(tuple(ll*t for t in x) for x in T)
    V=tuple(hi(x) for x in U)
    N+=1;d=max(k,d)
    i=next((i for i in range(3) if max(row[i] for row in V)<=cut**2*D),None)
    if i is not None:
        counts[i]+=1;continue
    assert k<=16,(U,k)
    A,B,C=T
    X,Y,Z=mid(A,B),mid(B,C),mid(C,A)
    S += [((A,X,Z),k+1),((X,B,Y),k+1),((Z,Y,C),k+1),((X,Y,Z),k+1)]
zero=((0,),(0,),(0,))
FREE=0; BLOCK=1
P=[
    [(((0,),(0,),(0,1)),FREE),(((0,1),(1,),(1,)),BLOCK)],
    [(zero,FREE),(((0,),(0,1),(1,)),BLOCK),(((1,),(1,),(1,)),BLOCK)],
    [(zero,FREE),(((0,),(0,),(1,)),BLOCK),(((0,1),(1,),(1,)),BLOCK)],
]
def routes(n,state,mode,seed=0):
    if not n:
        yield zero
        return
    opts=P[mode[0]] if state==FREE else [(zero,FREE)]
    for j,(box,t) in enumerate(opts):
        for rest in routes(n-1,t,mode[1:],seed*3+j):
            yield tuple(tuple((a<<(n-1))^b for a in U for b in V) for U,V in zip(box,rest))
def independent(j):return j&(j>>1)==0
def ref(n,block):
    return Counter({(i,k,j):1 for i,k,j in product(range(2**n),repeat=3)
        if independent(j) and not(i&~k or k&~j) and not(block and j>>(n-1))})
tests=active=0
for n in range(1,8):
    for s in (FREE,BLOCK):
        R=ref(n,s)
        modes=product(range(3),repeat=n) if n<=5 else ((x,)*n for x in range(3))
        for mode in modes:
            out=Counter((i,k,j) for box in routes(n,s,mode) for i,k,j in product(*box)
                if independent(j) and not(i&~k or k&~j) and not(s and j>>(n-1)))
            assert out==R,(n,s,mode,out,R)
            tests+=1;active+=len(R)
print(json.dumps(dict(rectangular_dual='sum(u)+2*sqrt(prod(u))>=1',
    cap_per_bit=str(cut),simplex_nodes=N,maximum_subdivision_depth=d,triangle_action_counts=counts,
    finite_schedule_routing_checks=tests,integer_coefficient_checks=active,
    pressure='min rho of [[2z,2x],[1,0]],[[1,1+2y],[1,0]],[[1,1+2x],[1,0]]',
    unpromoted_lower_exact='(1+sqrt(13))/2'),indent=2))
