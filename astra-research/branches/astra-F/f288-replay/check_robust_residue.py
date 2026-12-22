"""Exact finite checks of robust radical elimination and semisimple occupancy."""
import itertools as it
import json
from random import Random
from fractions import Fraction as F
from math import ceil, comb

def rank(rows,q):
    M=[[x%q for x in A] for A in rows]
    if not M:return 0
    k=0
    for j in range(len(M[0])):
        r=next((r for r in range(k,len(M)) if M[r][j]),None)
        if r is None:continue
        M[k],M[r]=M[r],M[k]
        inv=pow(M[k][j],-1,q)
        M[k]=[x*inv%q for x in M[k]]
        for r in range(k+1,len(M)):
            z=M[r][j]
            if z:M[r]=[(a-z*b)%q for a,b in zip(M[r],M[k])]
        k+=1
    return k

def rvec(n,q,rng):
    return [rng.randrange(q) for _ in range(n)]

def dot(a,b,q):return sum(x*y for x,y in zip(a,b))%q

def one_fixture(d,h,a,b,q,rng):
    ex=list(it.product(range(d),repeat=h))
    n=len(ex)
    lookup={u:i for i,u in enumerate(ex)}
    deg=[sum(u) for u in ex]
    mult=[]
    for i,u in enumerate(ex):
        for j,v in enumerate(ex):
            w=tuple(x+y for x,y in zip(u,v))
            if w in lookup:mult.append((i,j,lookup[w]))
    def prod(x,y):
        z=[0]*n
        for i,j,k in mult:z[k]+=x[i]*y[j]
        return [v%q for v in z]
    def comp(k):
        L=[]
        for i in range(n):
            if deg[i]<k:
                x=[rng.randrange(q) if d0>=k else 0 for d0 in deg]
                x[i]=1;L.append(x)
            elif rng.randrange(3)==0:
                x=[0]*n;x[i]=1;L.append(x)
        return L
    U,V=comp(a),comp(b)
    D=[i for i in range(n) if deg[i]<a+b-1]
    T=[prod(u,v) for u,v in it.product(U,V)]
    assert rank([[x[i] for i in D] for x in T],q)==len(D)
    br=rng.randrange(1,4)
    bad_A=[rvec(n,q,rng) for _ in range(br)]
    bad_B=[rvec(n,q,rng) for _ in range(br)]
    bad_C=[rvec(n,q,rng) for _ in range(br)]
    core=[(i,j,k,rng.randrange(q)) for i,j,k in it.product(range(br),repeat=3)]
    def noisy(x,y):
        u=[dot(a,x,q) for a in bad_A]
        v=[dot(b,y,q) for b in bad_B]
        weights=[0]*br
        for i,j,k,c in core:weights[k]=(weights[k]+u[i]*v[j]*c)%q
        return [sum(c[l]*z for c,z in zip(bad_C,weights))%q for l in range(n)]
    def clean(x,y):return [(u-v)%q for u,v in zip(prod(x,y),noisy(x,y))]
    C=[clean(u,v) for u,v in it.product(U,V)]
    assert rank([[x[i] for i in D] for x in C],q)>=len(D)-br
    first=[clean([int(i==k) for i in range(n)],[int(j==0) for j in range(n)])
           for k in range(n) if deg[k]>=a]
    assert rank(first,q)>=sum(x>=a for x in deg)-br
    unit=next(x for x in U if x[0]==1)
    second=[clean(unit,[int(i==k) for i in range(n)])
            for k in range(n) if deg[k]>=b]
    assert rank(second,q)>=sum(x>=b for x in deg)-br

def semisimple(q,blocks,rng):
    n=sum(blocks);D=min(blocks)
    b=rng.randrange(0,n)
    # Independent bases obtained from a triangular ambient change, arbitrary removal.
    ambient=[[int(i==j) if j>=i else rng.randrange(q) for j in range(n)] for i in range(n)]
    omitted=set(rng.sample(range(n),b))
    V=[v for i,v in enumerate(ambient) if i not in omitted]
    assert rank(V,q)==n-b
    a=len(V)
    low=0
    I=set()
    caps=[]
    start=0
    for d in blocks:
        pr=[v[start:start+d] for v in V]
        rr=rank(pr,q)
        if rr<2:low+=d
        else:
            c=next(i for i,v in enumerate(pr) if any(v))
            t=next(i for i,v in enumerate(pr) if rank([pr[c],v],q)==2)
            I.update({c,t})
        caps.append((start,d,rr))
        start+=d
    assert low<=F(D,D-1)*b
    W=[V[i] for i in I]
    assert rank(W,q)==len(I) and len(I)<=2*len(blocks)
    expected=0
    for i,d,rr in caps:
        r=rank([w[i:i+d] for w in W],q)
        if rr>=2:assert r>=2
        expected+=d*(1-F(1,q**r))
    assert expected>=(1-F(1,q*q))*(n-low)
    if len(W)<=5:
        total=0
        for u in it.product(range(q),repeat=len(W)):
            x=[sum(a*v[j] for a,v in zip(u,W))%q for j in range(n)]
            total+=sum(d for i,d,_ in caps if any(x[i:i+d]))
        assert F(total,q**len(W))==expected

def detp(i):
    if i==0:return [1]
    a,b=[1],[-1,1]
    for _ in range(1,i):
        aa=[0]+b
        for j,x in enumerate(a):aa[j]-=x
        a,b=b,aa
    return b

def squarefree(f,p):
    a=[i*x%p for i,x in enumerate(f) if i]
    b=[x%p for x in f]
    while a and not a[-1]:a.pop()
    while a:
        while len(b)>=len(a):
            k=len(b)-len(a)
            z=b[-1]*pow(a[-1],-1,p)
            for i,c in enumerate(a):b[i+k]=(b[i+k]-z*c)%p
            while b and not b[-1]:b.pop()
        b,a=a,b
    return len(b)==1

def main():
    rng=Random(288)
    radical=0
    for d,h,q in it.product((2,3,4),(1,2,3),(2,3,5)):
        if d**h>30:continue
        for a,b in it.product(range(1,4),repeat=2):
            one_fixture(d,h,a,b,q,rng);radical+=1
    field=0
    for q,blocks in it.product((2,3,5,7),((2,2),(2,3,4),(3,3,3,3),(4,5,8))):
        for _ in range(18):
            semisimple(q,blocks,rng);field+=1
    palette=[5,7,11,13,17,19,23,29,31,37,41,43]
    pw=0
    for p,r in it.product(palette,repeat=2):
        f=detp((r-1)//2)
        if p==r:
            d=(p-1)//2
            assert [x%p for x in f]==[comb(d,j)*pow(2,d-j,p)%p for j in range(d+1)]
        else:
            assert squarefree(f,p)
        pw+=1
    print(json.dumps({'status':'PASS','nilpotent_and_perturbed':radical,
                      'semisimple_first_kernel':field,'folded_residue_palette':pw},indent=2))

if __name__=='__main__':main()
