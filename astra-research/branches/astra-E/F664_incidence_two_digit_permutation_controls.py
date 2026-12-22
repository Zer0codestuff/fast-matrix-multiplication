from itertools import combinations,product
from functools import lru_cache
from collections import Counter
import json

P=101
def cmp(a,b):return a&~b==0
def chain(I,K,J):return tuple((i,k,j) for i,k,j in product(I,K,J) if cmp(i,k) and cmp(k,j))
def rk(cols):
    D={}
    for col in cols:
        col={i:x%P for i,x in col.items() if x%P}
        while col:
            p=min(col);s=col[p]
            if p not in D:
                q=pow(s,-1,P);D[p]={i:q*z%P for i,z in col.items()};break
            for i,z in D[p].items():
                a=(col.get(i,0)-s*z)%P
                if a:col[i]=a
                else:col.pop(i,None)
    return len(D)
def koszul_lower(support):
    if not support:return 0
    fs=[{z:k for k,z in enumerate(sorted(set(a[d] for a in support)))} for d in range(3)]
    sz=list(map(len,fs))
    TT=[tuple(fs[i][v] for i,v in enumerate(t)) for t in support]
    from math import comb
    out=max(sz)
    for K in ((0,1,2),(1,2,0),(2,0,1)):
        a,b,c=[sz[i] for i in K]
        for k in range(1,a-1):
            C=list(combinations(range(a),k))
            inds={(B,cc):j for j,(B,cc) in enumerate(product(combinations(range(a),k+1),range(c)))}
            M=[]
            for B,j in product(C,range(b)):
                v={}
                for triple in TT:
                    A,Q,R=[triple[i] for i in K]
                    if Q!=j or A in B:continue
                    ii=inds[(tuple(sorted((A,)+B)),R)]
                    v[ii]=v.get(ii,0)+(-1)**sum(x<A for x in B)
                M.append(v)
            x=rk(M);d=comb(a-1,k)
            out=max(out,(x+d-1)//d)
    return out
@lru_cache(None)
def lb(I,K,J):
    h=chain(I,K,J)
    t=[((i,k),(k,j),(i,j)) for i,k,j in h]
    n=len(t)
    v=koszul_lower(t)
    if n==4:
        # If Koszul not full, recognize UT2 4-monomial path: 3 modes of dimension 3,
        # four nodes with one overlap in each of the 3 legs (path of length3).
        already=[]
        ds=[]
        for k in range(3):
            ds.append(len(set(a[k] for a in t)))
            already.extend(tuple(pair) for b in set(a[k] for a in t) if (pair:=[i for i,a in enumerate(t) if a[k]==b]) and len(pair)>1)
        if ds==[3,3,3] and sorted(Counter(x for E in already for x in E).values())==[1,1,2,2]:
            v=max(v,4)
    if n==8:v=max(v,7)
    return n,v
def part():
    Z=tuple(range(4))
    for I in combinations(Z,2):
        if 0 not in I:continue
        yield I,tuple(i for i in Z if i not in I)
hist=Counter()
records=[]
for S in product(list(part()),repeat=3):
    diag=[lb(*p) for p in product(*S)]
    v=sum(q for n,q in diag)
    assert sum(n for n,q in diag)==16
    hist[v]+=1
    records.append(dict(parts=S,tiles=diag,lower=v))
best=min(x['lower'] for x in records)
print(json.dumps(dict(histogram=hist,minimum=best,cases=records),indent=2))
