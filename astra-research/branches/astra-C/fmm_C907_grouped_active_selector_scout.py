"""Finite two-bit local selector search. Exact score, heuristic assignment search."""
from itertools import product
from random import Random
from math import log2

rng=Random(1709)
c0=log2(4/3)
def geometry(A,n):
    masks=[];w=[]
    for t in range(n):
        S={a for a in A if a^t in A}
        w.append(len(S))
        V=[v for v in range(n) if S and all(x^v in S for x in S)]
        if len(V)>0:
            assert t in V
            masks.append((t,V))
    return w,masks

def evaluate(A,n,trials=8,sweeps=2000):
    w,M=geometry(A,n);m=len(A)
    K=(2,2,4)
    best=int(1e9);bestW=None
    for trial in range(trials):
        W=[]
        for t,V in M:
            p,q=(0,t) if trial==0 else (rng.choice(V),rng.choice(V))
            W.append((p,q,t^p^q))
        occ=[[0]*n for _ in range(3)]
        for R in W:
            for j,r in enumerate(R):occ[j][r]+=1
        z=m*m+sum(K[j]*w[x] for j in range(3) for x in range(n) if occ[j][x])
        for tt in range(sweeps):
            i=rng.randrange(len(M));t,V=M[i];p,q=rng.choice(V),rng.choice(V)
            N=(p,q,t^p^q);R=W[i]
            ds=sum(K[j]*(w[b]*(occ[j][b]==0)-w[a]*(occ[j][a]==1)) for j,(a,b) in enumerate(zip(R,N)) if a!=b)
            if ds<=0 or rng.random() < 2**(-ds/(0.2+0.12*m*(1-tt/sweeps))):
                for j,(a,b) in enumerate(zip(R,N)):occ[j][a]-=1;occ[j][b]+=1
                W[i]=N;z+=ds
            if z<best:best=z;bestW=tuple(W)
    p=m*m+sum(K[j]*sum(w[v] for v in {R[j] for R in bestW}) for j in range(3))
    assert p==best
    return c0/(1+0.5*log2(best/m**2)+0.5*c0*log2(m)),best,bestW

P={(a<<2)|b for a,b in product(range(3),repeat=2)}
print("product ternary",evaluate(P,16),flush=True)
for n in (16,32):
 for m in ((5,6,7,8,9,10,11,12) if n==16 else (8,9,10,11,12,13,14,16)):
    best=(0,0,None)
    for it in range(35):
        A=set(rng.sample(range(n),m))
        q,v,z=evaluate(A,n,4,1000)
        if q>best[0]:best=(q,v,tuple(sorted(A)))
    print(f"n={n} m={m}: best α={best[0]:.10f}, numerator {best[1]}, A {best[2]}",flush=True)
