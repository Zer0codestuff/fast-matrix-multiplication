#!/usr/bin/env python3
import json, random
from math import comb
from itertools import product,combinations
from pathlib import Path
from verify_C1160_octonion_local_compression import support, rank, rat_rref, P

def weights(supp):
    z,ps=rat_rref([[int(p[i]==k) for i in range(3) for k in range(7)] for p in supp]); N=[]
    for b in range(21):
        if b in ps:continue
        w=[0]*21;w[b]=1
        for i,j in enumerate(ps):w[j]=-z[i][b]
        N.append(w)
    assert all(len({tuple(w[7*d+j] for w in N) for j in range(7)})==7 for d in range(3))
    # Distinct weights in all the physical modes; exact stabilizer.
    v=[sum(w[j]*100**u for u,w in enumerate(N))*4 for j in range(21)]
    assert all(v[p[0]]+v[7+p[1]]+v[14+p[2]]==0 for p in supp)
    return [int(x) for x in v]

def kos(supp,i,p,d,trials=1):
    axes=[sorted({q[i] for q in supp}) for i in range(3)];j,k=(i+1)%3,(i+2)%3
    ss=list(combinations(range(d),p));tt=list(combinations(range(d),p+1));
    rid={(b,K):x for x,(b,K) in enumerate(product(axes[k],tt))};cid={(b,K):x for x,(b,K) in enumerate(product(axes[j],ss))}
    rr=0
    for _ in range(trials):
        X={x:[rng.randint(-2,2) for _ in range(d)] for x in axes[i]} if d<len(axes[i]) else {x:[int(l==r) for l in range(d)] for r,x in enumerate(axes[i])}
        M=[[0]*len(cid) for _ in rid]
        wedge=[[(b,tuple(sorted(K+(b,))),(-1)**sum(x<b for x in K)) for b in range(d) if b not in K] for K in ss]
        for u in supp:
            for K,ww in zip(ss,wedge):
                cc=cid[u[j],K]
                for b,T,sg in ww:
                    M[rid[u[k],T]][cc]+=sg*X[u[i]][b]
        rr=max(rr,rank(M))
    return rr,comb(d-1,p)

rng=random.Random(1161006)
if __name__=='__main__':
    supp={q for j in range(1,7) for q in support(j)}
    print('stabilizer weights',weights(supp),flush=True)
    out=[]
    for x in range(7):
        T={t for t in supp if t[0]!=x}
        dims=[len({u[i] for u in T}) for i in range(3)]; a=[]
        for i in range(3):
            for n,p in ((3,1),(4,1),(5,2),(6,2),(6,3),(7,3)):
                if n>dims[i]:continue
                rr,b=kos(T,i,p,n,3 if n<dims[i] else 1); a.append([i,n,p,rr,b])
        z=dict(cut=x,dims=dims,results=a,lower=max((rr+b-1)//b for i,n,p,rr,b in a));out.append(z)
        print(x,dims,z['lower'],max((rr/b,i,n,p) for i,n,p,rr,b in a),flush=True)
    Path('C-FMM-1161-TORUS-SIX-SITE-KOSZUL.json').write_text(json.dumps(dict(weights=weights(supp),cuts=out),indent=2)+'\n')
