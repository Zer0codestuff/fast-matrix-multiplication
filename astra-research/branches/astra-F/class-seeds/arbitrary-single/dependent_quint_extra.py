#!/usr/bin/env python3
"""Check all exceptional five-term removal types against rank-48 flip components."""
from split_incident_flip import *
from collections import Counter,deque
from subprocess import run
from sys import argv

def gadget(ix,old):
    r0=[rank1(*t,(5,5,5)) for t in old];T=xor_words(r0)
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3
        D={sum(y<<(5*k) for k in range(5) if x>>k&1) for x,y in product(range(1,32),repeat=2)}
        J=[sum(t[b]<<(5*k) for k in range(5) if t[a]>>k&1) for t in old]
        assert all(xor_words(J[j] for j in range(5) if w>>j&1) not in D for w in range(1,32) if w.bit_count()>1)
    p=run([str(H/'dependent_quint_extra.run')]+[str(v) for t in old for v in t],capture_output=True,check=True,text=True)
    hh,*rest=p.stdout.splitlines();pool=set()
    for row in rest:
        Y=tuple(tuple((int(w)>>j)&31 for j in (0,5,10)) for w in row.split())
        assert len(Y)==len(set(Y))==6 and xor_words(rank1(*x,(5,5,5)) for x in Y)==T
        pool.add(tuple(sorted(Y)))
    spl=set()
    for j in range(5):
        for m in range(3):
            for d in range(1,32):
                if d==old[j][m]:continue
                A=list(old[j]);B=list(A);A[m]=d;B[m]^=d;R=list(old);R[j]=tuple(A);R.append(tuple(B))
                spl.add(tuple(sorted(R)))
    assert spl<=pool
    todo=deque(spl);lev={t:0 for t in spl};ct=Counter()
    while todo:
        X=todo.popleft()
        for i,j in combinations(range(6),2):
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
    return {'type':ix,'old':old,'counts':ct,'enumeration':hh,'distances':Counter(lev.values()),'exceptional':sorted(pool-set(lev))}
if __name__=='__main__':
    A=[];C=json.loads((H/'seed_removed_5_types.json').read_text())
    for i,c in enumerate(C):
        if len(argv)>1 and i!=int(argv[1]):continue
        X=c['terms'];r=c['rank_type'];p=max(range(3),key=lambda j:r[j]);order=[j for j in range(3) if j!=p]+[p]
        X=tuple(tuple(t[j] for j in order) for t in X)
        R=gadget(i,X);A.append(R)
        print(i,dict(R['counts']),dict(R['distances']),R['enumeration'],flush=True)
        (H/('dependent_quint_extra_gadgets'+('_'+argv[1] if len(argv)>1 else '')+'.json')).write_text(json.dumps(A,separators=(',',':'))+'\n')
