from collections import Counter,defaultdict
from itertools import product,combinations
from pathlib import Path
from math import comb
import json
P=Path(__file__).parent
D=P.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
Z=json.loads(D.read_text())['slot_factors']

def orders(leg,a,x):
    Q=[]
    for e,poly in leg:
        if not poly:Q.append(999);continue
        X=defaultdict(int)
        for k,c in poly:
            for j in range(k[a]+1):
                u=list(k);u[a]=j
                z=comb(k[a],j)*x**(k[a]-j)
                X[tuple(u)]+=c*z
        deg=min(u[a] for u,c in X.items()if c)
        Q.append(deg-e[2*a+x])
    return Q

out=Counter();results={}
for h in range(3):
    for x in (0,1):
        V=[[orders(v,h,x)for v in z]for z in Z]
        for asize,bsize,csize in product(range(2,5),repeat=3):
            subsets=[list(combinations(range(4),k))for k in (asize,bsize,csize)]
            best=99;chosen=None
            for A,B,C in product(*subsets):
                I=[4*i+j for i in A for j in B];J=[4*j+k for j in B for k in C];K=[4*k+i for k in C for i in A]
                cost=0
                for X,Y,W in V:
                    a=min(X[j]for j in I);b=min(Y[j]for j in J);c=min(W[j]for j in K)
                    q=a+b+c
                    if q<0:cost=99;break
                    if q==0:cost+=1
                out['checked_cut_and_exceptional_parameter_profiles']+=1
                if cost<best:best=cost;chosen=(A,B,C)
            if chosen:
                results[f'{h}:{x}:{asize},{bsize},{csize}']=[best,chosen]
out['certified_structural_regular_specializations']=len(results)
W={'counts':dict(out),'successes':results}
print(json.dumps(W,indent=2))
(P/'exceptional_profile_scout.json').write_text(json.dumps(W,indent=2)+'\n')

