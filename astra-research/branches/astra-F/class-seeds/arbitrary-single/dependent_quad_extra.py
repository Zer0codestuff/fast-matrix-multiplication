#!/usr/bin/env python3
"""Exhaust five dyads for the three deficient four-term residual types in 4^3."""
from split_incident_flip import *
from collections import deque,Counter
from itertools import combinations_with_replacement
def Gadget(typ):
    aa,bb={
     'one3':([1,2,3,4],[1,2,4,8]),
     'one4':([1,2,4,7],[1,2,4,8]),
     'two33':([1,2,3,4],[1,2,4,3])}[typ]
    base=(1,2,4,8);old=tuple(zip(aa,bb,base))
    def mat(a,b):return sum(b<<(4*i) for i in range(4) if (a>>i)&1)
    D={mat(a,b):(a,b) for a,b in product(range(1,16),repeat=2)}
    truth=[mat(a,b) for a,b in zip(aa,bb)]
    pool=set();ct=Counter()
    for C0 in combinations_with_replacement(range(1,16),5):
        S={};kernel=[]
        for i,v in enumerate(C0):
            w=1<<i
            while v:
                j=v.bit_length()-1
                if j not in S:S[j]=(v,w);break
                u,z=S[j];v^=u;w^=z
            if not v:kernel.append(w)
        if len(S)!=4:continue
        ct['C_lists']+=1
        assert len(kernel)==1
        K=kernel[0];K1=[i for i in range(5) if K>>i&1]
        U=[0]*5
        for j,x in enumerate(base):
            v=0
            while x:
                u,z=S[x.bit_length()-1];x^=u;v^=z
            for i in range(5):
                if v>>i&1:U[i]^=truth[j]
        if any(U[i] not in D for i in range(5) if not(K>>i&1)):continue
        i0=K1[0]
        for x in D:
            E=x^U[i0]
            V=[u^E if K>>i&1 else u for i,u in enumerate(U)]
            if any(V[i] not in D for i in K1):continue
            R=tuple(sorted((D[m][0],D[m][1],c) for m,c in zip(V,C0)))
            if len(set(R))!=5:continue
            pool.add(R)
    spl=set()
    for j in range(4):
        for m in range(3):
            for d in range(1,16):
                if d==old[j][m]:continue
                A=list(old[j]);B=list(A);A[m]=d;B[m]^=d;R=list(old);R[j]=tuple(A);R.append(tuple(B))
                spl.add(tuple(sorted(R)))
    assert spl<=pool
    todo=deque(spl);lev={t:0 for t in spl}
    while todo:
        X=todo.popleft()
        for i,j in combinations(range(5),2):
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
    return {'old':old,'counts':ct,'distances':Counter(lev.values()),'exceptional':sorted(pool-set(lev))}
if __name__=='__main__':
    A={}
    for t in ('one3','one4','two33'):
        Q=Gadget(t);A[t]=Q
        print(t,dict(Q['counts']),dict(Q['distances']),flush=True)
    (H/'dependent_quad_extra_gadgets.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
