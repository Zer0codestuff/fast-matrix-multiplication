"""Independent exact rational audit of every ambiguous auxiliary-only prefix."""
from verify import D, W,states,sign_normal
import math,itertools,collections,json
H=json.loads((D/'rational.json').read_text())['checks']
P=(1<<61)-1
n=len(states);A=[tuple(sum(a[z%7]*b[z//7]*c for z,c in enumerate(w)) for a,b in H) for w in states]+[(1,0),(0,1)]
weights=collections.Counter(map(sign_normal,W));weights=[weights[w] for w in states]
vectors=states+[(0,)*63]*2
def canon(a,k,p,b):
    v=[a*x+b*y for x,y in zip(vectors[k],vectors[p])]
    return v
def cover_limit(edges,budget):
    if not edges:return 0
    e=next(iter(edges))
    allowable=[weights[j]+cover_limit([g for g in edges if j not in g],budget-weights[j]) for j in e if weights[j]<=budget]
    return min(allowable,default=budget+1)
output=[]
mt=math.comb(n+2,2)
assert (P-2)>62*math.comb(mt,2)
for u,v in [(1,0),(0,1)]:
    buckets={};tested=0
    for (i,(a,b)),(j,(c,d)) in itertools.combinations(enumerate(A),2):
        det=a*d-b*c;assert det and det%P
        x=u*d-v*c;y=a*v-b*u
        if x:assert x%P
        if y:assert y%P
        q=canon(x,i,j,y)
        if not any(q):continue
        support=tuple(jj for jj,h in [(i,x),(j,y)] if jj<n and h)
        g=math.gcd(det,*q)*(1 if det>0 else -1)
        key=(det//g,)+tuple(x//g for x in q)
        buckets.setdefault(key,set()).add(support);tested+=1
    dist=collections.Counter(cover_limit(list(h),3) for h in buckets.values())
    assert max(dist)==3
    output.append(dict(syndrome=[u,v],rational_classes=len(buckets),distinct_explanations=sum(map(len,buckets.values())),cover_cost_histogram=dict(dist),pair_explanations_before_dedup=tested))
print(json.dumps(dict(prefix_pair_count=mt,polynomial_root_bound=62*math.comb(mt,2),rational_replay=output),indent=2))
