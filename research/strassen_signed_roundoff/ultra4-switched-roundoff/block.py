"""Generate product-path factors for repeated two-state column-switch kernel."""
from scout import *
def digits(t,n):
    d=[(t//4**(n-j-1))%4 for j in range(n)]
    a=b=0
    for x in d:a,b=2*a+x//2,2*b+x%2
    return (2**n)*a+b
def makeblock(depth,mask,phase=0,standard=False):
    ori=base();T=[[],[],[]]
    def rec(d,s,F):
        if not d:
            for k in range(3):T[k].append(F[k])
            return
        for r in range(7):
            rec(d-1,(s^(mask>>r&1)) if not standard else 0,[kron(f,ori[s][k][r])for k,f in enumerate(F)])
    rec(depth,phase,[[1],[1],[1]])
    return T
def traceorder(T,depth):
    old=[digits(i,depth)for i in range(4**depth)]
    R=[]
    for A in T:
        Y=[]
        for a in A:
            y=[0]*len(a)
            for i,j in enumerate(old):y[j]=a[i]
            Y.append(y)
        R.append(Y)
    return R
def emit(T):
    U,V,W=T
    for g in range(len(W[0])):
        ix=[i for i in range(len(W))if W[i][g]];assert ix
        s=[len(U[0]),len(ix)]
        for t in (U,V):
            for i in ix:
                a=[(k,c)for k,c in enumerate(t[i])if c];s.append(len(a));s.extend(u for p in a for u in p)
        yield ' '.join(map(str,s))
