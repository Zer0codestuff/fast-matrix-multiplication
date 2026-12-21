from fractions import Fraction as F
from itertools import chain
from math import comb, factorial
import json

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def val(a,x):
    y=0
    for c in reversed(a):
        y=y*x+c
    return y

def rem(a,f):
    a=list(a)
    d=len(f)-1
    while len(a)>d:
        q=a.pop()
        i=len(a)-d
        for j in range(d):
            a[i+j]-=q*f[j]
    return a+[0]*(d-len(a))

def prodpol(roots):
    a=[1]
    for x in roots:
        a=mul(a,[-x,1])
    return a

def coordinates(v):
    v=list(v)
    return tuple(sum((-1)**(i-j)*comb(i,j)*v[j] for j in range(i+1))
                 for i in range(len(v)))

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def unit(d):
    return [[int(i==j) for j in range(d)] for i in range(d)]

def rankmod(a,p):
    a=[[x%p for x in row] for row in a]
    h=0
    for j in range(len(a[0])):
        i=next((i for i in range(h,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[i],a[h]=a[h],a[i]
        row=[x*pow(a[h][j],-1,p)%p for x in a[h]]
        for i in range(h+1,len(a)):
            c=a[i][j]
            if c:
                a[i]=[(x-c*y)%p for x,y in zip(a[i],row)]
        h+=1
        if h==len(a):
            break
    return h

def det(a):
    a=[r[:] for r in a]
    h=1
    for j in range(len(a)-1):
        assert a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                m=a[j][j]*a[i][k]-a[i][j]*a[j][k]
                assert m%h==0
                a[i][k]=m//h
        h=a[j][j]
    return a[-1][-1]

def prime(t):
    return t>1 and all(t%i for i in range(2,int(t**.5)+1))

def run(d,p,a):
    r=2*d-1
    L=factorial(r-1)
    ap=p**a
    m=p*ap
    s=1+L*((ap-1)*pow(L,-1,m)%m)
    assert s>1 and s%L==1%L and s%m==ap
    f=prodpol(s*i for i in range(d))
    f0=prodpol(range(d))
    assert all((x-y)%L==0 for x,y in zip(f,f0))
    polys=[[F(x,factorial(j)) for x in prodpol(range(j))] for j in range(d)]
    E=[[comb(i,j) for j in range(d)] for i in range(r)]
    decode=[]
    for w in range(r):
        num=prodpol(i for i in range(r) if i!=w)
        den=(-1)**(r-1-w)*factorial(w)*factorial(r-1-w)
        pol=[F(x,den) for x in num]
        assert [val(pol,i) for i in range(r)]==[int(i==w) for i in range(r)]
        df,d0=rem(pol,f),rem(pol,f0)
        assert all((x-y).denominator==1 for x,y in zip(df,d0))
        assert [val(d0,i) for i in range(d)]==[int(i==w) for i in range(d)]
        dec=coordinates(val(df,i) for i in range(d))
        assert all(z.denominator==1 for z in dec)
        decode.append([int(z) for z in dec])
    D=[list(row) for row in zip(*decode)]
    assert mm(D,E)==unit(d)
    cols=[coordinates(val(rem([0]+b,f),i) for i in range(d)) for b in polys]
    assert all(z.denominator==1 for z in chain.from_iterable(cols))
    C=[[int(z) for z in row] for row in zip(*cols)]
    assert C==mm(D,[[i*x for x in row] for i,row in enumerate(E)])
    G=[[comb(s*i,j) for j in range(d)] for i in range(d)]
    assert det(G)==s**(d*(d-1)//2)
    assert mm(G,C)==[[s*i*x for x in row] for i,row in enumerate(G)]
    ct=unit(d)
    powers=[]
    for h in range(d):
        cols=[coordinates(val(rem([0]*h+b,f),i) for i in range(d)) for b in polys]
        direct=[[int(z) for z in row] for row in zip(*cols)]
        assert all(z.denominator==1 for z in chain.from_iterable(cols))
        assert ct==direct
        powers.append(ct)
        scale=1 if not h else s
        for i in range(d):
            for j in range(d):
                assert sum(D[i][l]*(l**h)*scale*E[l][j] for l in range(r))==scale*ct[i][j]
        ct=mm(C,ct)
    assert rankmod(C,p)==d-1
    assert rankmod(powers[-1],p)==1 and rankmod(ct,p)==0
    ys=[(s//ap)*j%p for j in range(d)]
    for i in range(d):
        for j in range(d):
            u=1
            for h,y in enumerate(ys):
                if h!=j:
                    u=u*(y-ys[i])%p
            assert bool(u)==(i==j)
    split=trivial=0
    for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,p):
        if s%q:
            assert rankmod(G,q)==d
            split+=1
        else:
            assert all(s*x%q==0 for h in range(1,d) for row in powers[h] for x in row)
            trivial+=1
    return dict(d=d,p=p,depth=a,s_bits=s.bit_length(),coefficients=d**3,nodes=r,
                residue_split=split,residue_identity=trivial,resolvent_poles=d*d)

cases=[]
for d in range(2,17):
    p=next(x for x in range(2*d-1,4*d+5) if prime(x))
    for a in (1,4):
        cases.append(run(d,p,a))
print(json.dumps(dict(cases=cases,fixtures=len(cases),covers={
    k:sum(row[k] for row in cases) for k in
    ("coefficients","residue_split","residue_identity","resolvent_poles")
}), sort_keys=True))

