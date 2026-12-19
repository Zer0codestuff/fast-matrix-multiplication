#!/usr/bin/env python3
"""Exhaust one-extra decompositions of the (2,3,3) three-product near-diagonal gadget."""
from split_incident_flip import *
from collections import defaultdict,deque,Counter

def gadget():
    shape0=(3,3,3);W=list(product(range(1,8),repeat=3))
    D={t:rank1(*t,shape0) for t in W}
    old=((1,1,1),(2,2,2),(3,4,4))
    T=xor_words(D[t] for t in old)
    P=defaultdict(list)
    for i,j in combinations(range(len(W)),2):P[D[W[i]]^D[W[j]]].append((i,j))
    pool=set()
    for x,I in P.items():
        if x>(y:=x^T):continue
        for ij,kl in product(I,P.get(y,())):
            K=tuple(sorted(set(ij+kl)))
            if len(K)==4:pool.add(tuple(W[i] for i in K))
    splits=set()
    for j in range(3):
        for m in range(3):
            for d in range(1,8):
                if d==old[j][m]:continue
                A=list(old[j]);B=list(A);A[m]=d;B[m]^=d
                U=list(old);U[j]=tuple(A);U.append(tuple(B))
                splits.add(tuple(sorted(U)))
    assert splits<=pool
    dep={x:0 for x in splits};todo=deque(splits);edges=0
    while todo:
        X=todo.popleft()
        for i,j in combinations(range(4),2):
            for m in range(3):
                if X[i][m]!=X[j][m]:continue
                for a in range(3):
                    if a==m:continue
                    Y=tuple(sorted(map(tuple,flip(X,i,j,m,a))))
                    if not all(all(v) for v in Y):continue
                    assert Y in pool
                    edges+=1
                    if Y not in dep:dep[Y]=dep[X]+1;todo.append(Y)
    return {'total':len(pool),'direct_splits':len(splits),'reachable':len(dep),'distances':dict(Counter(dep.values())),'edges':edges,'not_reachable':sorted(pool-set(dep))}
if __name__=='__main__':
    W=gadget()
    print({k:v for k,v in W.items() if k!='not_reachable'},'not_reachable',len(W['not_reachable']),flush=True)
    (H/'dependent_triple_extra_gadget.json').write_text(json.dumps(W,separators=(',',':'))+'\n')
