"""Exhaustive two-bit terminal state partition palettes; exact upper via positive pressure witness."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from F668_certify_incidence_true_rectangular_oracle import scaling
from F667_certify_incidence_slab_menu import D,mid,power,bm
import json
I=range(4)
ref=[tuple(t for t in product(I,repeat=3) if not(t[0]&~t[1] or t[1]&~t[2] or t[2]&(t[2]>>1) or (s and (t[2]>>1)))) for s in [0,1]]
def palette(source,allow):
    cells=ref[source]
    cand={}
    for mask in range(1,1<<len(cells)):
        sub=[t for k,t in enumerate(cells) if mask>>k&1]
        span=[set(x) for x in zip(*sub)]
        # any box that visits this exact mask can be shrunk to its projections
        live=sum(1<<k for k,t in enumerate(cells) if all(a in R for a,R in zip(t,span)))
        if live!=mask:continue
        targets={t[2]&1 for t in sub}
        if not allow and len(targets)>1:continue
        cand[mask]=(min(targets),tuple(map(len,span)))
    @lru_cache(None)
    def covers(m):
        if not m:return [()]
        minbit=m&-m
        return sorted(set(tuple(sorted([cand[a],*v])) for a in cand if (m&a)==a and a&minbit for v in covers(m^a)))
    return covers((1<<len(cells))-1)
P={mode:[palette(s,mode) for s in [0,1]] for mode in [False,True]}
def stats(a):return tuple(sorted(Counter(a).items()))
def gm(ux,box):
    p=[power(n,u,scale=Q(1)) for n,u in zip(box,ux)]
    return bm(bm(p[0],p[1]),p[2])
@lru_cache(None)
def hi(ux,pattern):
    val=[0,0]
    for (s,box),count in pattern:
        val[s]+=count*gm(ux,box)[1]
    return tuple(val)
def proof(mode,cut):
    r=cut**2*D
    P0,P1=map(lambda a:list(map(stats,a)),P[mode])
    @lru_cache(None)
    def max_row(U,p):
        v=[hi(x,p) for x in U]
        return tuple(max(x) for x in zip(*v))
    @lru_cache(None)
    def pat(U,s):
        return [max_row(U,p) for p in (P1 if s else P0)]
    q0,q1=Q(0),Q(1)
    stack=[(((q1,q0,q0),(q0,q1,q0),(q0,q0,q1)),0)]
    n=depth=0
    accepts=Counter()
    while stack:
        T,k=stack.pop()
        n+=1;depth=max(k,depth)
        radial=scaling(T)
        U=tuple(tuple(radial*t for t in q) for q in T)
        F=pat(U,0);B=pat(U,1)
        # Shared positive h=(1,t): t>=c/(r-d) in B and t<=(r-a)/b in F.
        lo,j=min((Q(c)/(r-d),j) for j,(c,d) in enumerate(B) if d<r)
        i=next((i for i,(a,b) in enumerate(F) if a+lo*b<=r),None)
        if i is not None:
            accepts[i,j]+=1;continue
        assert k<20,(T,k,lo,max(F))
        A0,H,I0=T
        X,Y,Z=mid(A0,H),mid(H,I0),mid(I0,A0)
        stack += [((A0,X,Z),k+1),((X,H,Y),k+1),((Z,Y,I0),k+1),((X,Y,Z),k+1)]
    return dict(cut=str(cut),nodes=n,depth=depth,policy_pairs=[dict(f=P0[i],b=P1[j],use=m) for (i,j),m in accepts.items()])
out=dict(profiles={str(mode):list(map(len,P[mode])) for mode in [True,False]},
   native_lower_exact='sqrt(3+sqrt(3))',native=proof(False,Q(2177,1000)),
   padded=proof(True,Q(2169,1000)))
print(json.dumps(out,indent=2))
