import itertools as it
import json
import random
from fractions import Fraction as F
from math import prod

rng=random.Random(277041)
cnt={"strassen_base":0,"strassen_powers":0,"heterogeneous_transform":0,
     "transpose_transform":0,"tile_outputs":0,"square_work_guards":0,
     "heterogeneous_work_guards":0}
U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
W=[[1,0,0,1,-1,0,1],[0,0,1,0,1,0,0],[0,1,0,1,0,0,0],[1,-1,1,0,0,1,0]]
def tp(A): return [list(z) for z in zip(*A)]
def mod(x,p): return x%p if p else x
def mv(A,x,p):
    return [mod(sum(a*b for a,b in zip(row,x)),p) for row in A]
def idx(word,ds):
    z=0
    for i,d in zip(word,ds): z=z*d+i
    return z
def direct(maps,x,p):
    ins=[len(A[0]) for A in maps]; outs=[len(A) for A in maps]
    iw=list(it.product(*map(range,ins)))
    return [mod(sum(x[j]*prod(A[o][i] for A,o,i in zip(maps,ow,ww))
                     for j,ww in enumerate(iw)),p)
            for ow in it.product(*map(range,outs))]
def tiled(A,cols,rowtile,coltile,p):
    r=len(A); d=len(A[0]); L=len(cols)
    out=[[0]*r for _ in cols]
    for j in range(0,L,coltile):
        for i in range(0,r,rowtile):
            B=[row[:] for row in A[i:i+rowtile]]
            for l in range(j,min(j+coltile,L)):
                out[l][i:i+len(B)]=mv(B,cols[l],p)
                cnt["tile_outputs"]+=len(B)
    return out
def seq(maps,x,p,order=None):
    ds=[len(A[0]) for A in maps]
    for j in order if order is not None else range(len(maps)):
        A=maps[j]; other=[i for i in range(len(ds)) if i!=j]
        labels=list(it.product(*(range(ds[i]) for i in other)))
        cols=[]
        for w in labels:
            a=[0]*len(ds)
            for h,i in enumerate(other): a[i]=w[h]
            co=[]
            for h in range(ds[j]):
                a[j]=h; co.append(x[idx(a,ds)])
            cols.append(co)
        tr=tiled(A,cols,2,3,p)
        nd=ds[:]; nd[j]=len(A); nx=[0]*prod(nd)
        for w,col in zip(labels,tr):
            a=[0]*len(ds)
            for h,i in enumerate(other): a[i]=w[h]
            for h,v in enumerate(col): a[j]=h; nx[idx(a,nd)]=v
        x=nx; ds=nd
    return x
def flat(A,k):
    return [A[sum((v//2)*2**(k-1-j) for j,v in enumerate(w))]
             [sum((v%2)*2**(k-1-j) for j,v in enumerate(w))]
            for w in it.product(range(4),repeat=k)]
for a in range(4):
    for b in range(4):
        for c in range(4):
            i,j=divmod(a,2); h,l=divmod(b,2); z,w=divmod(c,2)
            v=sum(W[c][s]*U[s][a]*V[s][b] for s in range(7))
            assert v==int(j==h and z==i and w==l)
            cnt["strassen_base"]+=1
for p in (0,2,3,5,7,11):
    for k in (1,2,3):
        n=2**k
        for _ in range(3):
            A=[[rng.randrange(-5,6) for _ in range(n)] for _ in range(n)]
            B=[[rng.randrange(-5,6) for _ in range(n)] for _ in range(n)]
            a=seq([U]*k,flat(A,k),p)
            b=seq([V]*k,flat(B,k),p)
            z=seq([W]*k,[mod(x*y,p) for x,y in zip(a,b)],p,list(reversed(range(k))))
            C=[[mod(sum(A[i][h]*B[h][j] for h in range(n)),p)
                for j in range(n)] for i in range(n)]
            assert z==flat(C,k)
            cnt["strassen_powers"]+=n*n
for p in (0,2,3,7):
    for _ in range(50):
        k=rng.randrange(2,5)
        maps=[]
        for j in range(k):
            d=rng.randrange(1,5); r=rng.randrange(2,5)
            maps.append([[rng.randrange(-3,4) for _ in range(d)] for _ in range(r)])
        # Literal rectangular dense matrices, each row shares input length.
        ins=[len(A[0]) for A in maps]
        x=[rng.randrange(-8,9) for _ in range(prod(ins))]
        assert seq(maps,x,p)==direct(maps,x,p)
        cnt["heterogeneous_transform"]+=prod(len(A) for A in maps)
        trans=list(map(tp,maps)); w=[rng.randrange(-8,9) for _ in range(prod(len(A) for A in maps))]
        assert seq(trans,w,p,list(reversed(range(k))))==direct(trans,w,p)
        cnt["transpose_transform"]+=prod(ins)
def rootceil(a,k):
    lo,hi=0,1
    while hi**k<a: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<a: lo=m
        else: hi=m
    return hi
assert F(9,4)*19/(F(9,4)+19)-2==F(1,85)
for n in list(range(2,65))+[128,257,1024,10**5]:
    d=n*n; R0=rootceil(n**9,4); B0=n**19
    assert (R0-1)**4<n**9<=R0**4
    for r in (R0,R0+1,2*R0,max(R0,n**3)):
        for k in (10,11,12,16,24):
            R=r**k
            L=[r**j*d**(k-1-j) for j in range(k)]
            assert r*sum(L)<=7*R
            assert k*r*B0<=5*R
            calls=sum(((r+R0-1)//R0)*((l+B0-1)//B0)*R0*B0 for l in L)
            assert calls<=24*R
            cnt["square_work_guards"]+=1
# p=2, q=3, eps0=1/2, valid heterogeneous condition D_i^6<=R/r_i.
# Includes varied d_i, rank_i and k. Check exact normalized ledger.
for _ in range(2000):
    k=rng.randrange(4,13); Ds=[rng.randrange(2,13) for _ in range(k)]
    rs=[D*D+rng.randrange(D*D) for D in Ds]; R=prod(rs)
    if any(D**6>R//r for D,r in zip(Ds,rs)): continue
    L=[prod(rs[:j])*prod(Ds[j+1:]) for j in range(k)]
    assert sum(r*l for r,l in zip(rs,L))<=2*R
    assert sum(r*D**3 for r,D in zip(rs,Ds))<=2*R
    cnt["heterogeneous_work_guards"]+=1
print(json.dumps(cnt,sort_keys=True,separators=(",",":")))
