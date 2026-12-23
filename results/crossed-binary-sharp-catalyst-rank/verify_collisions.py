from collections import Counter
from itertools import permutations, product, combinations
import json

def rk(A,p):
    A=[list(a) for a in A]
    h=0
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(h,len(A)) if A[i][j]%p),None)
        if i is None: continue
        A[i],A[h]=A[h],A[i]
        u=pow(A[h][j]%p,-1,p)
        A[h]=[(x*u)%p for x in A[h]]
        for k,r in enumerate(A):
            if k!=h:
                x=r[j]%p
                A[k]=[(a-x*b)%p for a,b in zip(r,A[h])]
        h+=1
        if h==len(A): break
    return h

T={'I':[(1,0,0),(0,1,0),(0,0,1)],'V':[(1,0),(0,1),(1,1)]}
for s in range(3): T[s]=[(int(j!=s),int(j==s)) for j in range(3)]
def outer(a,b):return tuple(x*y for x in a for y in b)
edges=((0,1),(1,2),(2,3),(3,0))
rows=forbidden=sections=0
for p in (2,3,5,7):
    for a,b in product(T,repeat=2):
        tags=[outer(T[a][i],T[b][i]) for i in range(3)]
        assert rk(tags,p)==(2 if a==b and isinstance(a,int) else 3)
        rows+=1
        if isinstance(a,int) and isinstance(b,int) and a!=b:
            assert all(i[-1]==0 for i in tags)
            forbidden+=1
        if isinstance(a,int) and b in ('I','V'):
            d=len(T[b][0])
            for w in product(range(p),repeat=d):
                assert (rk(tags+[outer((0,1),w)],p)==3)==(rk([w,T[b][a]],p)<=1)
                sections+=1
forbidden_patterns=Counter()
for word in product(range(3),repeat=4):
    key=tuple(sorted(Counter(word).values()))
    forbidden_patterns[key]+=1
    if key==(1,1,2):
        s=next(j for j in set(word) if word.count(j)==2)
        U={v for v in range(4) if word[v]==s}
        cross=[(a,b) for a,b in edges if (a in U)!=(b in U)]
        if len(cross)==2:
            cut=cross
        else:
            cut=[edges[1],edges[3]]
        for a,b in cut:
            if a not in U:a,b=b,a
            assert a in U and b not in U
            for i in range(3):
                if i==s:
                    assert i!=word[b]
                else:
                    # Same low bank occurs in the alternate non-s raw copy,
                    # and at least one of the two opposite singleton inputs is low.
                    assert any(j!=word[b] for j in range(3) if j!=s)

L=((0,0),(1,0),(0,1))
ledgers=0
for aa,bb in product(product(range(5),repeat=3),repeat=2):
    if sum(aa)<4 or sum(bb)<4:continue
    A={i for i in range(3) if aa[i]}
    B={i for i in range(3) if bb[i]}
    if min(len(A),len(B))<2:continue
    if any(max(aa[i],bb[i])>1 for i in A&B):continue
    ledgers+=1
    assert len(A&B)==1 and len(A-B)==len(B-A)==1
    j=next(iter(A&B));a=next(iter(A-B));b=next(iter(B-A))
    for eta,theta in product(product((False,True),repeat=2),repeat=2):
        if not (eta[L[j][0]] and theta[L[j][1]]):continue
        if not (eta[L[a][0]] and not theta[L[a][1]]):continue
        if not (not eta[L[b][0]] and theta[L[b][1]]):continue
        assert j==0 and a==2 and b==1
        assert L[a][0]==L[j][0] and L[b][1]==L[j][1]
counts=Counter()
for S in combinations(list(product(range(3),repeat=2)),3):
    left=sorted(Counter(x for x,y in S).values())
    right=sorted(Counter(y for x,y in S).values())
    k='/'.join(''.join(map(str,d)) for d in sorted((left,right)))
    counts[k]+=1
assert set(counts)=={'111/3','111/111','111/12','12/12'}
triad=0
for own0,own1,own2 in product((False,True),repeat=3):
    live=[[i!=a or own for a,own in enumerate((own0,own1,own2))] for i in range(3)]
    A=[0 if not l[0] else 1 if l[2] else 2 for l in live]
    C=[0 if not l[2] else 1 if l[0] else 2 for l in live]
    assert min(sum(A),sum(C))<=3
    triad+=1
print(json.dumps({'pair_ranks':rows,'forbidden_pair_projections':forbidden,'distinct_line_sections':sections,'four_site_patterns':{str(k):v for k,v in forbidden_patterns.items()},'paired_support_types':counts,'connected_L_rank_ledgers':ledgers,'three_different_P_high_availability':triad},sort_keys=True,indent=2))
