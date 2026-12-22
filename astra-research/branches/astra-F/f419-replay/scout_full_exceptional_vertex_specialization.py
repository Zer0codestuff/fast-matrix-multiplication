from collections import Counter,defaultdict
from itertools import permutations,product
from pathlib import Path
from math import comb,gcd
from functools import reduce
import json
P=Path(__file__).parent
D=P.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
Z=json.loads(D.read_text())['slot_factors']
def lead(leg,h,x):
    details=[]
    for e,poly in leg:
        if not poly:details.append((999,e,{}));continue
        X=defaultdict(int)
        for k,c in poly:
            for j in range(k[h]+1):
                u=list(k);u[h]=j
                z=comb(k[h],j)*x**(k[h]-j)
                X[tuple(u)]+=c*z
        deg=min(u[h]for u,c in X.items()if c)
        Y={}
        for u,c in X.items():
            if c and u[h]==deg:
                t=list(u);t[h]=0
                Y[tuple(t)]=c*((-1)**e[2*h+1] if x==0 else 1)
        v=deg-e[2*h+x]
        y=e.copy();y[2*h:2*h+2]=[0,0]
        details.append((v,y,Y))
    v=min(z[0]for z in details)
    return v,[[e,[[list(k),c]for k,c in W.items()]if u==v else []]for u,e,W in details]
def specialize(Z,h,x):
    L=[];profile=Counter()
    for z in Z:
        F=[lead(A,h,x)for A in z]
        t=sum(v for v,A in F)
        profile[t]+=1
        if t==0:L.append([A for v,A in F])
    if any(v<0 for v in profile):return None,dict(profile)
    return L,dict(profile)

O={};all_full=[]
for a in permutations(range(3)):
    for x in product((0,1),repeat=3):
        F=Z;T=[]
        for h,t in zip(a,x):
            F,stats=specialize(F,h,t);T.append(stats)
            if F is None:break
        O[str((a,x))]=T
        if F is not None:
            all_full.append({'order':a,'svals':x,'retained':len(F),'factors':F})
def eval_leg(A,q):
    ret=[]
    for e,poly in A:
        acc=sum(v*prod(a**b for a,b in zip(q,t))for t,v in poly)
        d=prod(q[j//2]**e[j] if j%2==0 else (q[j//2]-1)**e[j] for j in range(6))
        g=gcd(acc,d);ret.append((acc//g,d//g))
    den=reduce(lcm,(d for a,d in ret),1)
    g=reduce(gcd,(a*(den//d)for a,d in ret),0)
    return g,den
def prod(x):
    p=1
    for a in x:p*=a
    return p
def lcm(a,b):return abs(a*b)//gcd(a,b)

branches=[('generic',Z,tuple(range(3)))]
for i in range(3):
    for x in (0,1):
        W,profile=specialize(Z,i,x)
        if W is not None:branches.append((f'{i}:{x}',W,tuple(j for j in range(3)if j!=i)))
cand=[-5,-4,-3,-2,-1,2,3,4,5,6]
C={}
for ID,F,vars in branches:
    best=9999;W=[];found=[]
    for t in product(cand,repeat=len(vars)):
        q=[2]*3
        for i,j in zip(vars,t):q[i]=j
        z=[]
        for i,S in enumerate(F):
            V=[eval_leg(A,q)for A in S]
            ds=prod(d for g,d in V);ns=prod(g for g,d in V)
            if ns%ds:z.append((i, ds//gcd(ds,ns)))
        no=len(z)
        if no<best:best=no;W=[(q,z)]
        elif no==best:W.append((q,z))
        if not no:found.append(q)
    C[ID]={'rank_if_integer':len(F),'examined':len(cand)**len(vars),'minimum_nonintegral':best,'closest_examples':W[:12],'exact_Z_cases':found}
X={'all_regular_0_or_1_profiles':[(d['order'],d['svals'],d['retained'])for d in all_full],'ordered_pole_stats':O,'scalar_triplets':C}
print(json.dumps({'binary_point_profiles':len(all_full),'scalar_triplets':C},indent=2))
(P/'exceptional_full_isolated_vertex_after_leading.json').write_text(json.dumps(X,indent=2)+'\n')

