#!/usr/bin/env python3
"""Complete rank-n+1 reachability for residual n-product gadgets with a full mode."""
from split_incident_flip import *
from collections import Counter,defaultdict,deque
from itertools import combinations
from sys import argv

def gadget(ix,old):
    n=len(old);shape0=(n,n,n);LIM=1<<n;MAX=LIM-1
    old=tuple(old);truth=xor_words(rank1(*t,shape0) for t in old)
    r0=[list(t) for t in zip(*old)]
    assert len(system_cols(r0[2]))==n
    def mat(a,b):return sum(b<<(n*i) for i in range(n) if (a>>i)&1)
    def split(d):
        b=next(((d>>(n*i))&MAX for i in range(n) if (d>>(n*i))&MAX),0)
        if not b:return (0,0)
        a=0
        for i in range(n):
            z=(d>>(n*i))&MAX
            if z and z!=b:return (0,0)
            if z:a|=1<<i
        return (a,b)
    # Certify rank n target and no non-native rank-one dyad inside its slice pencils.
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3
        W0=[mat(t[a],t[b]) for t in old]
        assert len(system_cols(W0))==n
        for k in range(1,LIM):
            if k.bit_count()==1:continue
            if all(split(xor_words(W0[j] for j in bits(k)))):
                return {'type':ix,'status':'extra rank-one in old dyad span','mode':m,'subset':k}
    W=[mat(t[0],t[1]) for t in old]
    basis={}
    for i,w in enumerate(W):
        z=1<<i
        while w:
            j=w.bit_length()-1
            if j not in basis:basis[j]=(w,z);break
            x,y=basis[j];w^=x;z^=y
        assert w
    def reduce(w):
        z=0
        for j in sorted(basis,reverse=True):
            if w>>j&1:
                x,y=basis[j];w^=x;z^=y
        return w,z
    D=defaultdict(set)
    for k in range(1,LIM):
        v=xor_words(W[j] for j in bits(k))
        R=[(v>>(n*i))&MAX for i in range(n)]
        C=[sum((w>>i&1)<<j for j,w in enumerate(R)) for i in range(n)]
        b=list(system_cols(R).values());a=list(system_cols(C).values())
        assert len(a)==len(b)>0
        M=set()
        if len(a)==1:
            M={mat(a[0],y) for y in range(1,LIM) if y!=b[0]}|{mat(x,b[0]) for x in range(1,LIM) if x!=a[0]}
        elif len(a)==2:
            A=(a[0],a[1],a[0]^a[1]);B=(b[0],b[1],b[0]^b[1])
            M={mat(x,y) for x,y in product(A,B) if all(split(v^mat(x,y)))}
        else:continue
        for x in M:
            q,z=reduce(x)
            if q:D[q].add(x)
    spl=set()
    for j in range(n):
        for m in range(3):
            for d in range(1,LIM):
                if d==old[j][m]:continue
                A=list(old[j]);B=list(A);A[m]=d;B[m]^=d;R=list(old);R[j]=tuple(A);R.append(tuple(B))
                spl.add(tuple(sorted(R)))
    pool=set(spl);ch=Counter();ctrl=Counter()
    for s,B in D.items():
        ch[len(B)]+=1
        L=sorted(B);Z=[reduce(v)[1] for v in L]
        for k in range(2,1+min(len(L),n+1)):
            for SS in combinations(range(len(L)),k):
                bb=[Z[j]^Z[SS[0]] for j in SS[1:]]
                if len(system_cols(bb))!=k-1:continue
                for I in combinations(range(n),n+1-k):
                    J=[1<<i for i in I]+bb
                    if len(system_cols(J))!=n:continue
                    V=[W[i] for i in I]+[L[j] for j in SS]
                    E={};ct=[0]*(n+1)
                    for i,v in enumerate(V):
                        z=1<<i
                        while v:
                            p=v.bit_length()-1
                            if p not in E:E[p]=(v,z);break
                            x,y=E[p];v^=x;z^=y
                        assert v
                    for i,c in enumerate(r0[2]):
                        v=W[i];z=0
                        while v:
                            x,y=E[v.bit_length()-1];v^=x;z^=y
                        for q in bits(z):ct[q]^=c
                    assert all(ct)
                    X=tuple(sorted((*split(v),c) for v,c in zip(V,ct)))
                    assert xor_words(rank1(*t,shape0) for t in X)==truth
                    pool.add(X);ctrl[k]+=1
    todo=deque(spl);lev={t:0 for t in spl};ct=Counter()
    while todo:
        X=todo.popleft()
        for i,j in combinations(range(n+1),2):
            for m in range(3):
                if X[i][m]!=X[j][m]:continue
                for a in range(3):
                    if a==m:continue
                    Y=tuple(sorted(map(tuple,flip(X,i,j,m,a))))
                    if not all(all(v) for v in Y):continue
                    assert Y in pool
                    ct['edges']+=1
                    if Y not in lev:lev[Y]=lev[X]+1;todo.append(Y)
    ct.update({'total':len(pool),'direct_splits':len(spl),'reachable':len(lev),'not_reachable':len(pool)-len(lev)})
    return {'type':ix,'status':'complete','old':old,'counts':ct,'buckets':ch,'branch_sizes':ctrl,'distances':Counter(lev.values()),'exceptional':sorted(pool-set(lev))}
if __name__=='__main__':
    A=[];n=int(argv[1]);C=json.loads((H/f'seed_removed_{n}_types.json').read_text())
    for i,c in enumerate(C):
        if len(argv)>2 and i!=int(argv[2]):continue
        X=c['terms'];r=c['rank_type'];p=max(range(3),key=lambda j:r[j]);order=[j for j in range(3) if j!=p]+[p]
        if r[p]!=n:continue
        X=tuple(tuple(t[j] for j in order) for t in X)
        R=gadget(i,X);A.append(R)
        print(i,R['status'],dict(R.get('counts',{})),dict(R.get('buckets',{})),flush=True)
        (H/(f'dependent_full_axis_bucket_{n}'+('_'+argv[2] if len(argv)>2 else '')+'.json')).write_text(json.dumps(A,separators=(',',':'))+'\n')
