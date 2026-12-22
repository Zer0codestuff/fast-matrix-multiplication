"""Exact finite and integer stencils and neutral-wire checks for C886."""
from itertools import product,combinations_with_replacement
from math import comb

def gf3():
    def d(x):
        return [(x//3**i)%3 for i in range(4)]
    def f(x):
        return sum((v%3)*3**i for i,v in enumerate(x))
    for poly in product(range(3),repeat=4):
        if not poly[0]:continue
        def mul(x,y):
            X,Y=d(x),d(y)
            out=[0]*7
            for i,j in product(range(4),repeat=2):out[i+j]+=X[i]*Y[j]
            for i in range(6,3,-1):
                for j in range(4):out[i-4+j]-=out[i]*poly[j]
            return f(out[:4])
        def pw(x,n):
            v=1
            while n:
                if n&1:v=mul(v,x)
                x=mul(x,x);n>>=1
            return v
        if pw(3,80)==1 and pw(3,40)!=1 and pw(3,16)!=1:
            assert len({pw(3,j) for j in range(80)})==80
            return poly,d,mul,pw
poly,d,mul,pw=gf3()
rows=[[1]+d(t)+d(pw(t,2)) for t in range(81)]
ed=0
for i,j,h in combinations_with_replacement(range(9),3):
    assert sum(x[i]*x[j]*x[h] for x in rows)%3==0
    ed+=1
print("GF(3^4) defining lower coeffs",poly,"exact trace/Vandermonde bit basis triple moments",ed)
for k in range(2,10):
    D=3*k+1; g=229; N=0
    moments=[[1]+[t*(t+g)**j for j in range(k)] for t in range(D+1)]
    for i,j,h in combinations_with_replacement(range(k+1),3):
        assert sum((-1)**t*comb(D,t)*v[i]*v[j]*v[h] for t,v in enumerate(moments))==0
        N+=1
    print("Z stencil k",k,"nodes",D+1,"verified moments",N)
tot=0
for L in range(2,8):
    def ok(orient):
        return all(a==1 or b==-1 for a,b in zip(orient,orient[1:]))
    for z in product((-1,0,1),repeat=L):
        if not ok(z):continue
        free=[i for i,v in enumerate(z) if not v]
        for repl in product((-1,1),repeat=len(free)):
            expanded=list(z)
            for i,v in zip(free,repl):expanded[i]=v
            assert ok(expanded)
            assert expanded[0]!=-1 or all(x==-1 for x in expanded)
            tot+=1
print("neutral old-edge wire orientation extensions checked",tot)
