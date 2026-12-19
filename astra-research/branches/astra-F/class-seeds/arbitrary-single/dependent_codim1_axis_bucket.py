#!/usr/bin/env python3
"""Complete rank-n+1 reachability for residual n-product gadgets with a codim-one mode."""
from dependent_full_axis_bucket import *
from itertools import combinations_with_replacement

def gadget1(ix,old):
    n=len(old);shape0=(n,n,n);LIM=1<<n
    old=tuple(old);truth=xor_words(rank1(*t,shape0) for t in old)
    r0=[list(t) for t in zip(*old)]
    assert len(system_cols(r0[2]))==n-1
    def mat(a,b):return sum(b<<(n*i) for i in range(n) if (a>>i)&1)
    D={mat(a,b):(a,b) for a,b in product(range(1,LIM),repeat=2)}
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3
        W0=[mat(t[a],t[b]) for t in old]
        assert len(system_cols(W0))==n
        for k in range(1,LIM):
            if k.bit_count()==1:continue
            if xor_words(W0[j] for j in bits(k)) in D:
                return {'type':ix,'status':'extra rank-one in old dyad span','mode':m,'subset':k}
    W0=[mat(t[0],t[1]) for t in old]
    T=[xor_words(d for d,c in zip(W0,r0[2]) if c>>j&1) for j in range(n)]
    W=system_cols(T)
    assert len(W)==n-1
    pivot=sorted(W,reverse=True)
    def syn(x):
        for j in pivot:
            if x>>j&1:x^=W[j]
        return x
    B=defaultdict(list)
    for x in D:B[syn(x)].append(x)
    ZZ=tuple(B[0]);assert len(ZZ)<=n-3
    r=n+1;pool=set()
    for j in range(n):
        for m in range(3):
            for d in range(1,LIM):
                if d==old[j][m]:continue
                A=list(old[j]);C=list(A);A[m]=d;C[m]^=d;R=list(old);R[j]=tuple(A);R.append(tuple(C))
                pool.add(tuple(sorted(R)))
    spl=set(pool);ctrl=Counter()
    fast=Path(str(H/'dependent_codim1_fast.run'))
    if len(argv)>=4 and argv[3]=='fast':
        from subprocess import run
        z=run([str(fast),str(n)]+[str(y) for t in old for y in t],capture_output=True,check=True,text=True)
        words,*rows=z.stdout.splitlines();ctrl['cpp']=' '+words
        for a in rows:
            X=tuple(sorted(tuple((int(w)>>k)&(LIM-1) for k in (0,n,2*n)) for w in a.split()))
            assert len(X)==r and xor_words(rank1(*t,shape0) for t in X)==truth
            pool.add(X)
    def solve_set(V,ker):
        E={};K=[]
        for i,v in enumerate(V):
            z=1<<i
            while v:
                p=v.bit_length()-1
                if p not in E:E[p]=(v,z);break
                x,y=E[p];v^=x;z^=y
            if not v:K.append(z)
        if len(K)!=ker:return
        U=[0]*r
        for j,v in enumerate(T):
            z=0
            while v:
                i=v.bit_length()-1
                if i not in E:return
                x,y=E[i];v^=x;z^=y
            for i in bits(z):U[i]^=1<<j
        if K:assert ker==1;opts=range(LIM);KC=set(bits(K[0]))
        else:opts=(0,);KC=set()
        for arg in opts:
            C=[c^arg if i in KC else c for i,c in enumerate(U)]
            if not all(C):continue
            X=tuple(sorted((*D[v],c) for v,c in zip(V,C)))
            if len(set(X))!=r:continue
            assert xor_words(rank1(*t,shape0) for t in X)==truth
            pool.add(X);ctrl['solved_qdim_'+str(2-ker)]+=1
    # A one-dimensional quotient needs at least n distinct A/B dyads.
    usefast=len(argv)>=4 and argv[3]=='fast'
    for s,B0 in ([] if usefast else B.items()):
        if not s or len(ZZ)+len(B0)<n:continue
        L=ZZ+tuple(B0)
        for V in combinations_with_replacement(L,r):
            if len(set(V))<n:continue
            solve_set(V,1)
    # A two-dimensional quotient needs n+1 distinct dyads. If all three
    # nonzero buckets were singletons, |W rank-one|+3 <=n, so one is repeated.
    K=set()
    SS=list(s for s in B if s)
    for a,A in ([] if usefast else B.items()):
        if not a or len(A)<2:continue
        for b in SS:
            if a==b:continue
            c=a^b
            w=tuple(sorted((a,b,c)))
            if w in K:continue
            L=ZZ+tuple(A)+tuple(B[b])+tuple(B.get(c,()))
            if len(L)<r:continue
            K.add(w)
            for V in combinations(L,r):solve_set(V,0)
    todo=deque(spl);lev={t:0 for t in spl};ct=Counter()
    while todo:
        X=todo.popleft()
        for i,j in combinations(range(r),2):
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
    return {'type':ix,'status':'complete','old':old,'counts':ct,'buckets':Counter(map(len,B.values())),'tested_planes':len(K),'solved':ctrl,'distances':Counter(lev.values()),'exceptional':sorted(pool-set(lev))}
if __name__=='__main__':
    A=[];n=int(argv[1]);C=json.loads((H/(f'seed_removed_{n}_types'+('_no_full' if 'no_full' in argv[4:] else '')+'.json')).read_text())
    for i,c in enumerate(C):
        if len(argv)>2 and argv[2]!='all' and i!=int(argv[2]):continue
        X=c['terms'];r=c['rank_type'];p=max(range(3),key=lambda j:r[j]);order=[j for j in range(3) if j!=p]+[p]
        if r[p]!=n-1:continue
        X=tuple(tuple(t[j] for j in order) for t in X)
        R=gadget1(i,X);A.append(R)
        print(i,R['status'],dict(R.get('counts',{})),dict(R.get('buckets',{})),R.get('tested_planes'),flush=True)
        (H/(f'dependent_codim1_axis_bucket_{n}'+('_'+argv[2] if len(argv)>2 and argv[2]!='all' else '')+'.json')).write_text(json.dumps(A,separators=(',',':'))+'\n')
