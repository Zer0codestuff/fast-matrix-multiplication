"""Small exact lower-shadow sizes for multiplicative-group exponent progressions."""
from math import gcd
from time import perf_counter

def sizes(L,b):
    Q=1<<L;M=Q-1;w=1<<b
    best=None
    for a in range(1,L):
        s=(1<<a)-1
        if M//gcd(M,s)<w:continue
        X=bytearray(Q)
        for i in range(1,w):
            j=i*s%M
            X[j]=X[M-j]=1
        for bit in range(L):
            v=1<<bit
            # vector-length bounded exact downward propagation
            for j in range(0,Q,2*v):
                X[j:j+v]=bytes(x|y for x,y in zip(X[j:j+v],X[j+v:j+2*v]))
        n=sum(X)
        if best is None or n<best[0]:best=(n,a)
    return best
for L in (8,10,12,14,16,18):
    for b in (L//2-1,L//2,L//2+1,L//2+2):
        n,a=sizes(L,b)
        print(f"L={L} b={b} optimal step 2^{a}-1 d={n} relative={n/(1<<L):.6f}",flush=True)
