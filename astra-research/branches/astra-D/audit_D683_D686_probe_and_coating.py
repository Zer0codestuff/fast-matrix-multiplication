"""Finite exact checks for D683's signed aggregation and D686's field coating."""
from itertools import product, combinations
import random,json

def vecadd(a,b,c=1):return tuple(x+c*y for x,y in zip(a,b))
def outer(a,b):return tuple(x*y for x in a for y in b)
def sumouter(A,B):
    return tuple(map(sum,zip(*(outer(a,b) for a,b in zip(A,B)))))
def aggregate(L):
    I=[tuple(int(i==j) for j in range(L)) for i in range(L)]
    A=I[:]; B=I[:]; old=sumouter(A,B);ops=0
    def check():
        assert sumouter(A,B)==old
        assert all(abs(c)<=1 for bank in (A,B) for x in bank for c in x)
        assert all(any(v) for bank in (A,B) for v in bank)
        assert len(set(A))==len(set(B))==L
    for j in range(1,L,2):
        i,h=j,j+1
        A[0]=vecadd(A[0],A[i]);B[i]=vecadd(B[i],B[0],-1);check();ops+=1
        A[0]=vecadd(A[0],A[h]);B[h]=vecadd(B[h],B[0],-1);check();ops+=1
        B[i]=vecadd(B[i],B[h],-1);A[h]=vecadd(A[h],A[i]);check();ops+=1
        B[0]=vecadd(B[0],B[i]);A[i]=vecadd(A[i],A[0],-1);check();ops+=1
    assert A[0]==(1,)*L
    assert B[0]==tuple(1 if i==0 or i%2 else -1 for i in range(L))
    return ops

def rem(f,g,p):
    f=list(f)
    for i in range(len(f)-1,len(g)-2,-1):
        a=f[i]
        for j,y in enumerate(g):
            f[i-len(g)+1+j]=(f[i-len(g)+1+j]-a*y)%p
    return tuple(f[:len(g)-1])

def field(p,e):
    divs=[q+(1,) for d in range(1,e//2+1) for q in product(range(p),repeat=d) if q[0]]
    r=next(f+(1,) for f in product(range(p),repeat=e)
           if f[0] and all(any(rem(f+(1,),q,p)) for q in divs))
    def add(a,b):return tuple((x+y)%p for x,y in zip(a,b))
    def sub(a,b):return tuple((x-y)%p for x,y in zip(a,b))
    def mul(a,b):
        u=[0]*(2*e-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:u[i+j]=(u[i+j]+x*y)%p
        return rem(u,r,p)
    def powers(a,n):
        v=(1,)+(0,)*(e-1);R=[]
        for i in range(n):
            v=mul(v,a);R.append(v)
        return R
    return r,sub,powers

def rk(rows,p):
    B={}
    for v in rows:
        v=[x%p for x in v]
        for j in range(len(v)):
            z=v[j]
            if z==0: continue
            if j in B:
                row=B[j];v=[(a-z*b)%p for a,b in zip(v,row)]
            else:
                h=pow(z,-1,p)
                B[j]=[(a*h)%p for a in v]
                break
    return len(B)

def dp(i,p):
    s=0
    while i:
        s+=i%p;i//=p
    return s
def trial(p,k):
    d=max(dp(i,p) for i in range(1,2*k))
    l=3*d//(p-1)+1; e=l+1
    r,sub,powers=field(p,e)
    Y={}
    for g in range(p):
        a=(g,)+(0,)*l; old=powers(a,2*k-1)
        for x in product(range(p),repeat=l):
            z=(g,)+x
            Y[(g,x)]=tuple(c for u,v in zip(powers(z,2*k-1),old) for c in sub(u,v))
    seen=[v for ((g,x),v) in Y.items() if any(x)];D=len(seen[0])
    assert len(set(seen))==len(seen) and all(any(v) for v in seen)
    for g in range(p):assert not any(Y[(g,(0,)*l)])
    rg=random.Random(p*100+k)
    trials=2500
    for n in range(1,k+1):
        for j in range(trials):
            assert rk(rg.sample(seen,n),p)==n
    for g in range(p):
      for s in range(20):
        f=[(rg.randrange(p),[rg.randrange(p) for j in range(D)]) for j in range(3)]
        acc=0
        for x in product(range(p),repeat=l):
            u=Y[(g,x)]
            t=1
            for c,w in f:t=t*(c+sum(a*b for a,b in zip(u,w)))%p
            acc=(acc+t)%p
        assert acc==0
    return dict(p=p,k=k,d=d,cube=l,nonzero_nodes=len(seen),
                full_grid_moment_tests=20*p,small_independent_family_tests=trials*k,
                irreducible=list(r))

out={'ternary_aggregation':{str(L):aggregate(L) for L in (1,3,5,7,9,15,21)},
     'difference_feature':[trial(p,k) for p,k in ((2,2),(2,3),(2,4),(3,3),(5,3))]}
print(json.dumps(out,indent=2))
