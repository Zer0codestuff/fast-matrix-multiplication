"""Finite engineering replay for D682's exact symbolic guard construction."""
from collections import defaultdict
from itertools import product, combinations
import random,json

N=1<<20
F=1<<10
COLS=list(range(18))+list(range(N-40,N))
p=2

def rankrows(rows,p):
    B={}
    for v in rows:
        v=[x%p for x in v]
        for j in range(len(v)):
            z=v[j]
            if z==0: continue
            if j in B:
                row=B[j];v=[(a-z*b)%p for a,b in zip(v,row)]
            else:
                h=pow(z,-1,p)
                B[j]=[(a*h)%p for a in v]
                break
    return len(B)

def gcol(leg,j,n):
    t=j//2;family=j%2
    if leg<2 and family==leg:
        if t==0:return {n:1} if n!=0 else {}
        if t==1:return {n:1} if n!=1 else {}
        if t==2:return {n:1} if n not in (0,1) else {}
        if t==3:return {n-1:1} if n>=1 else {}
        if t==4:return {n+1:1} if n+1<N else {}
        return {n-d:1 for d in (1,2) if n>=d}
    d=(N-4-t) if leg==2 else (N-15-t if leg==0 else N-22-t)
    X={n:1} if n<d else {}
    if leg==2 and family==1 and n==t+1:X[0]=1
    return X

def diag_data(leg,p,k):
    rs=[];D=[];g0=[]
    for c in COLS:
        C=[gcol(leg,j,c) for j in range(12)]
        key=sorted(set().union(*C))
        rr=[tuple(a.get(i,0) for a in C) for i in key]
        if rankrows(rs+rr,p)>rankrows(rs,p):
            rs+=rr;D.append(c);g0.append(C)
            if rankrows(rs,p)==12:break
    assert rankrows(rs,p)==12 and len(D)<=12
    marked=sorted({i for C in g0 for a in C for i in a})
    forbidden=set()|{i//F for i in marked}|{i%F for i in marked}
    choices=[i for i in range(F) if i not in forbidden]
    m=3*k+1
    blocks=[tuple(choices[i*m:(i+1)*m]) for i in range(len(marked)+2)]
    assert all(len(R)==m for R in blocks) and len({i for R in blocks for i in R})==m*len(blocks)
    marker={i:{r*F+r:1 for r in X} for i,X in zip(marked,blocks)}
    assert all(set(m0).isdisjoint(marked) for m0 in marker.values())
    trials=0
    cases=[]
    for s in range(1,min(3,k)+1):
        for inds in combinations(range(12),s):
            for vals in product(range(1,p),repeat=s):
                X=[0]*12
                for i,x in zip(inds,vals):X[i]=x
                cases.append(X)
    rng=random.Random(31079+leg+p+k)
    cases+= [[rng.randrange(1,p) if j in h else 0 for j in range(12)]
             for h in (set(rng.sample(range(12),min(12,k))) for _ in range(1000))]
    for coeff in cases:
        for cs in g0:
            b=defaultdict(int)
            for x,A in zip(coeff,cs):
                for i,y in A.items():
                    b[i]=(b[i]+x*y)%p
            a={i:y for i,y in b.items() if y}
            if not a:continue
            seen=defaultdict(int)
            for i,y in a.items():
                for j,z in marker[i].items(): seen[j]=(seen[j]+y*z)%p
            assert len([j for j,x in seen.items() if x])==m*len(a)
            assert all(j//F==j%F for j in seen)
            trials+=1
            break
        else:raise AssertionError(coeff)
    return {'diagnostic_columns':D,'marked_rows':len(marked),'test_guard_combinations':trials,
            'exact_marker_flattening_rank_floor':m}
out={str(p):{str(k):[diag_data(i,p,k) for i in range(3)] for k in (2,3,5,8)}
     for p in (2,3,5)}
print(json.dumps(out,indent=2))
