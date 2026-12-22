#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools,json

def add(a,b):
    v=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    while v and not v[-1]:v.pop()
    return v
def scale(a,c):return [x*c for x in a] if c else []
def mul(a,b):
    if not a or not b:return []
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v
def rem(a,f):
    w=list(a)
    while len(w)>=len(f):
        j=len(w)-len(f);c=w[-1]
        for i,z in enumerate(f):w[i+j]-=c*z
        while w and not w[-1]:w.pop()
    return w
def vp(x,p):
    if not x:return float('inf')
    a,b=Q(x).numerator,Q(x).denominator;j=0
    while a%p==0:a//=p;j+=1
    while b%p==0:b//=p;j-=1
    return j
def value(a,x):return sum(c*x**i for i,c in enumerate(a))
def interp(n):
    nodes=list(range(2*n-2))
    basis=[]
    for a in nodes:
        poly=[Q(1)]
        for b in nodes:
            if a!=b:poly=scale(mul(poly,[-b,1]),Q(1,a-b))
        basis.append(poly)
    last=[0]*(2*n-2)+[1]
    for a,p in zip(nodes,basis):last=add(last,scale(p,-a**(2*n-2)))
    return nodes,basis+[last]

def md(v,q):
    r=[a%q for a in v]
    while r and not r[-1]:r.pop()
    return r
def c(v,j):return v[j] if j<len(v) else 0
def mat(A,n,p,m,sol=True):
    rows=[[c(v,j)%m for v in A]+([int(j==0)] if sol else []) for j in range(n)]
    for i in range(n):
        k=next(k for k in range(i,n) if rows[k][i]%p)
        rows[i],rows[k]=rows[k],rows[i]
        z=pow(rows[i][i],-1,m);rows[i]=[x*z%m for x in rows[i]]
        for k in range(n):
            if k!=i:
                z=rows[k][i];rows[k]=[(x-z*y)%m for x,y in zip(rows[k],rows[i])]
    return [r[-1] for r in rows] if sol else True
def ev(g,v,f,m):
    r=[]
    for a in g[::-1]:r=md(rem(add(mul(r,v),[a]),f),m)
    return r
def powmod(a,j,f,q):
    r=[1]
    for _ in range(j):r=md(rem(mul(r,a),f),q)
    return r
def rootlift(g,f,p,L,s):
    M=p**3;n=len(f)-1;al=[0,1];newton=0
    dg=[j*x for j,x in enumerate(g)][1:]
    while ev(g,al,f,M):
        ga=ev(g,al,f,M); da=ev(dg,al,f,M)
        cols=[md(rem([0]*j+da,f),M) for j in range(n)]
        inv=mat(cols,n,p,M)
        al=md(add(al,scale(rem(mul(ga,inv),f),-1)),M)
        newton+=1
        assert newton<20
    # Reduction of the asserted B-module basis: powers of lifted alpha
    # times powers of w=g(x). Its nonsingular mod-p transition is enough.
    Vs=[]
    for j in range(s):
        for i in range(len(g)-1):
            Vs.append(md(rem(mul(powmod(g,j,f,p),powmod(al,i,f,p)),f),p))
    assert mat(Vs,n,p,p,False)
    return newton

rows=[];cc=0
for p,d,m,L in [(7,2,2,3),(11,3,2,2),(13,3,3,2),(17,4,2,1)]:
    # small hard-coded monic irreducible reductions. For d<=3,
    # no scalar roots suffices; x^4+3 over F17 has 3 as nonsquare.
    if d==2:g=[1,0,1]
    elif d==3:g=next([a,b,0,1] for a,b in itertools.product(range(1,p),range(p))
                     if all((t**3+b*t+a)%p for t in range(p)))
    else:
        g=[-3,0,0,0,1]
        assert pow(3,(p-1)//2,p)==p-1  # verify additionally by gcd Frobenius below
        assert all(value(g,t)%p for t in range(p))
        # x^4−3 divides x^(17^4)−x, but is coprime to x^(17²)−x;
        # direct monic quadratic factor exclusion over F17.
        for a,b in itertools.product(range(p),repeat=2):assert md(rem(g,[a,b,1]),p)
    cs=[p**L*(j+1) for j in range(m)]
    ps=[add(mul(g,g),[-c*c]) for c in cs]
    f=[1]
    for q in ps:f=mul(f,q)
    s=2*m;n=s*d;tape=[]
    for j,c0 in enumerate(cs):
        H=[1]
        for k,q in enumerate(ps):
            if k!=j:H=mul(H,q)
        den=1
        for k,c1 in enumerate(cs):
            if k!=j:den*=c0*c0-c1*c1
        assert vp(den,p)==(s-2)*L and rem(H,ps[j])==[den]
        embed=scale(H,Q(1,den))
        nodes,U=interp(2*d)
        residues=[rem([0]*i+[1],ps[j]) for i in range(n)]
        forms=[[value(v,a) for v in residues] for a in nodes]
        forms.append([c(v,2*d-1) for v in residues])
        for a,w in zip(forms,U):tape.append((a,rem(mul(embed,w),f)))
    for i,j in itertools.product(range(n),repeat=2):
        out=[]
        for a,w in tape:out=add(out,scale(w,a[i]*a[j]))
        assert out==rem([0]*(i+j)+[1],f)
        cc+=1
    cap=max(0,-min(vp(z,p) for a,w in tape for z in w))
    assert cap==(s-2)*L
    rows.append(dict(p=p,g=g,degree=d,fields=s,monogenic_dimension=n,
                     optimum=s*(2*d-1),paired_products=len(tape),
                     pole_before_threshold=(s-1)*L,pole_at_threshold=cap,
                     Hensel_steps=rootlift(g,f,p,L,s)))
print(json.dumps(dict(status='PASS',basis_products=cc,cases=rows),indent=2))
