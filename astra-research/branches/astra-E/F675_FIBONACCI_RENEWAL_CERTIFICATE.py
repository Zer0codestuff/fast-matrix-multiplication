"""Exact capped moment proof for large native middle-/column-pivot rectangle menus."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from F668_certify_incidence_true_rectangular_oracle import scaling
from F667_certify_incidence_slab_menu import D,mid,power
import json
cut=Q(2161,1000)
G=37
F=[0,1]
for n in range(2,G+1):F.append(F[-1]+F[-2])
P=Q(1619,1000)
# tail independent of u, using b<=2, p_J<=1, F_{g-1}<=phi^(g-2)
tail=2/P**2*(P/cut)**(G+1)/(1-P/cut)
@lru_cache(None)
def hi(u):
    x,y,z=[power(2,t,scale=Q(1))[1] for t in u]
    # row- or col-oriented true boxes, or single padded full square in D_1
    V=(D+x,D+y,Q(x*y,D))
    # K-fixed branching renewal moment O(1/cut)
    g=sum(Q(x*power(F[max(0,t-3)+2],u[2],scale=Q(1),sh=32)[1],D**2)/cut**t for t in range(2,G+1))
    return (*(t<=D*(cut**2-cut) for t in V),g+tail<1)
S=[(((Q(1),Q(0),Q(0)),(Q(0),Q(1),Q(0)),(Q(0),Q(0),Q(1))),0)]
N,d=0,0
counts=Counter()
while S:
    T,k=S.pop()
    ll=scaling(T)
    U=tuple(tuple(ll*t for t in x) for x in T)
    V=tuple(hi(x) for x in U)
    N+=1;d=max(k,d)
    i=next((i for i in range(4) if all(row[i] for row in V)),None)
    if i is not None:
        counts[i]+=1;continue
    assert k<=18,(U,k)
    A,B,C=T
    X,Y,Z=mid(A,B),mid(B,C),mid(C,A)
    S += [((A,X,Z),k+1),((X,B,Y),k+1),((Z,Y,C),k+1),((X,Y,Z),k+1)]
# Verify middle-pivot recurrence combinatorics by independent direct bit enumeration.
checks=0
for m in range(1,10):
    S=[i for i in range(2**m) if not i&(i>>1)]
    for k in S:
        J=sum(j&k==k for j in S)
        if k:
            loc=[t for t in range(m) if k>>t&1]
            U=F[max(0,loc[0]-1)+2]*F[max(0,m-loc[-1]-2)+2]
            for a,b in zip(loc,loc[1:]):U*=F[max(0,b-a-3)+2]
        else:U=F[m+2]
        assert U==J,(m,k,U,J)
        checks+=1
print(json.dumps(dict(cut=str(cut),nodes=N,max_depth=d,triangle_covers=counts,
    independent_supermask_count_replays=checks,tail_bound=float(tail),tail_truncation=G),indent=2))
