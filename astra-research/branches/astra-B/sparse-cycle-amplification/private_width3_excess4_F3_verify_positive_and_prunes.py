#!/usr/bin/env python3
"""Independent dense modular elimination controls for the F3 excess-four census."""
import json, random
from pathlib import Path
rt=Path(__file__).parent
db=json.loads((rt/'PRIVATE-WIDTH3-EXCESS4-F3-PROJECTIVE-HYPERPLANE-SCOUT.json').read_text())
R=[(m,a,b) for m,rs in db['allowed'] for a,b in rs]
g=json.loads((rt/'PRIVATE-WIDTH3-EXCESS4-F3-MARKED-EXACT-INTERSECTIONS.json').read_text())
E=[]
for i in range(4):
    for n in range(1,3**(3-i)):
        p=[0]*4;p[i]=1
        for j in range(i+1,4):p[j]=(n//(3**(j-i-1)))%3
        E.append(p)
assert len(E)==36
def rank(us,mask):
    ix=[j for j in range(36) if (mask>>j)&1]
    aa=[]
    for _,a,b in us:
        v=[((a>>j)&1)+2*((b>>j)&1) for j in ix]
        aa.append(v)
    n=0
    for j in range(len(ix)):
        i=next((k for k in range(n,len(aa)) if aa[k][j]),None)
        if i is None:continue
        aa[n],aa[i]=aa[i],aa[n]
        r=aa[n];t=r[j]
        for k in range(n+1,len(aa)):
            a=aa[k][j]*t%3
            if a:aa[k]=[(x-a*y)%3 for x,y in zip(aa[k],r)]
        n+=1
    return n
# Exactly the homogeneous Boolean-cubic grade through degree 3 in n=4.
mask=sum(1<<j for j,p in enumerate(E) if 2<=sum(p)<=3 and all(t<2 for t in p))
assert mask.bit_count()==10
asub=[z for z in R if z[0]&mask==mask]
assert rank(asub,mask)==10
# Unpruned literal dense loops on independently chosen test intersections,
# checking every sampled C++ upper prune against every submask of size 11
# when the parent is small.
rng=random.Random(92173)
t=0;good=0;rmax=0
Y=list(set(z[0] for z in R))
for _ in range(450):
    m=rng.choice(Y)
    q=rng.randrange(11,min(17,m.bit_count())+1)
    sub=rng.sample([j for j in range(36) if m&(1<<j)],q)
    y=sum(1<<j for j in sub)
    us=[z for z in R if (z[0]&y).bit_count()>=11 and (z[0]&y)&(z[1]|z[2])]
    ub=rank(us,y)
    covered=[z for z in us if z[0]&y==y]
    exact=rank(covered,y)
    rmax=max(rmax,exact)
    assert exact<=ub
    if 11<=q<=14 and ub<11:
        from itertools import combinations
        for sub in combinations(sub,11):
            s=sum(1<<j for j in sub)
            assert rank([z for z in R if z[0]&s==s],s)<11
            good+=1
    t+=1
assert g["answer"]==0 and len(g["stats"])==174
out=dict(dense_positive_rank=10,positive_mask=mask,positive_eligible_rows=len(asub),
         negative_different_dense_controls=t,upper_prunes_independent_combinations=good,
         max_check_rank=rmax,full_intersections=g["nodes"])
(rt/'PRIVATE-WIDTH3-EXCESS4-F3-INDEPENDENT-DENSE-CONTROLS.json').write_text(json.dumps(out,indent=2)+"\n")
print(out)
