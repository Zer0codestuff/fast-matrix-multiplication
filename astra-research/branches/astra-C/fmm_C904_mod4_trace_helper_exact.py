"""Exact independent full matched-tape fixture over Z/4, using binary torsion helpers."""
from random import Random
from itertools import product
L=9;q=1<<L;mask=q-1;poly=(1<<9)|(1<<4)|1

def bits(x):
    while x:
        l=x&-x;yield l.bit_length()-1;x^=l

def add(X,Y):
    a,b=X;c,d=Y
    return (a^c,b^d^(a&c))

def scale(X,c):
    a,b=X
    return ((a if c&1 else 0),(b if c&1 else 0)^(a if c&2 else 0))

def val(X,i):return ((X[0]>>i)&1)|(((X[1]>>i)&1)<<1)

def mul(X,Y):
    a,b=X;c,d=Y
    E=[0]*(2*L-1)
    for i in bits(a|b):
        for j in bits(c|d):E[i+j]+=val(X,i)*val(Y,j)
    for i in range(2*L-2,L-1,-1):
        for j in bits(poly^q):E[i-L+j]-=E[i]
    return (sum((u&1)<<i for i,u in enumerate(E[:L])),
            sum(((u>>1)&1)<<i for i,u in enumerate(E[:L])))

def pw(X,n):
    b=(1,0)
    while n:
        if n&1:b=mul(b,X)
        X=mul(X,X);n>>=1
    return b

def tr(X):
    u=X;s=(0,0)
    for i in range(L):
        s=add(s,u);u=mul(u,u)
    assert (s[0]|s[1])<2
    return val(s,0)

def translate(X,t):
    return tuple(sum(1<<(j^t) for j in bits(a)) for a in X)

def bitbasis(X):
    P={}
    for v in X:
        while v:
            i=v.bit_length()-1
            if i not in P:P[i]=v;break
            v^=P[i]
    return P

def module_free(U):
    P={};tors=[]
    for X in U:
        while X[0]:
            i=X[0].bit_length()-1
            if i not in P:
                P[i]=scale(X,val(X,i));break
            X=add(X,scale(P[i],-val(X,i)%4))
        else:
            tors.append(X[1])
    rank0=len(P)
    for v in tors:
        while v:
            i=v.bit_length()-1
            if i not in P:P[i]=(v,0);break
            v^=P[i][0]
    return list(P.values()),rank0

def pivot_with(A,ids):
    R={};J=[]
    for i in ids:
        x=A[i];y=1<<i
        while x:
            t=x.bit_length()-1
            if t not in R:
                R[t]=(x,y);J.append(i);break
            a,b=R[t];x^=a;y^=b
    return R,J

def get_row(V,i):
    return (sum(((x>>i)&1)<<j for j,(x,y) in enumerate(V)),
            sum(((y>>i)&1)<<j for j,(x,y) in enumerate(V)))

def solve_binary(R,x):
    y=0
    while x:
        a,b=R[x.bit_length()-1]
        x^=a;y^=b
    return y

def solve_routing(V,H):
    D=len(V)
    vals={j:get_row(V,j) for j in H}
    code={j:x[0] for j,x in vals.items()}
    R,J=pivot_with(code,H)
    assert len(R)==D
    def solve(t):
        X=get_row(V,t)
        c0=solve_binary(R,X[0])
        for j in bits(c0):X=add(X,scale(vals[j],3))
        assert not X[0]
        c1=solve_binary(R,X[1])
        for j in bits(c1):X=add(X,scale(vals[j],2))
        assert not any(X)
        return add((c0,c1),scale((1<<t,0),3))
    return solve

def dot(X,Y):
    a,b=X;c,d=Y
    return ((a&c).bit_count()+2*((a&d).bit_count()+(b&c).bit_count()))%4

tau=[pw((x,0),q) for x in range(q)]
assert len(set(tau))==q and all(x==pw(x,q) for x in tau)
def run(reps):
    F=[];G=[]
    for e in reps:
        orb={e*(1<<j)%(q-1) for j in range(L)}
        z=L*L//len(orb)
        F.append([pow(z,-1,4)*tr(pw(t,e))%4 if t!=(0,0) else 0 for t in tau])
        G.append([tr(pw(t,(-e)%(q-1))) if t!=(0,0) else 0 for t in tau])
    T={};U=[(mask<<(q-L),0)]  # replaced with const below, exponent zero means all points.
    U=[((1<<q)-1,0)]
    then=(2,0)
    for p,r in product(range(len(reps)),repeat=2):
        x=[F[p][i]*G[r][i]%4 for i in range(q)]
        T[p,r]=(sum((a&1)<<i for i,a in enumerate(x)),sum((a>>1)<<i for i,a in enumerate(x)))
        y=add(T[p,r],((1<<q)-2, (1<<q)-2)) if p==r else T[p,r]
        U.extend(translate(y,t) for t in range(q))
    V,r0=module_free(U);D=len(V)
    if 2*D>q:
        print(f"q={q} reps {reps}: reduced module ranks unit {r0}, saturated {D}; too many for a finite two-helper fixture")
        return
    ev=[get_row(V,t)[0] for t in range(q)];rng=Random(1700+len(reps))
    for k in range(104):
        ids=list(range(q));rng.shuffle(ids)
        _,H0=pivot_with(ev,ids)
        h=set(H0);_,H1=pivot_with(ev,[i for i in ids if i not in h])
        if len(H0)==len(H1)==D:break
    else: raise RuntimeError("no packed bases in this finite fixture")
    assert set(H0).isdisjoint(H1)
    ck=0
    for H,S in ((H0,[i for i in range(q) if i not in set(H0)]),(H1,H0)):
        solve=solve_routing(V,H);routing={i:solve(i) for i in S}
        for a in S:
            for p,r in product(range(len(reps)),repeat=2):
                v=translate(T[p,r],a)
                for i in S:
                    assert dot(v,routing[i])==int(i==a and p==r)
                    ck+=1
    print(f"q={q} reps {reps}: unit rank {r0}, saturated {D}, disjoint helpers; {ck} exact mod4 decoded diagonal coefficients")

for reps in ((0,77),(0,7),(0,7,21),(0,7,21,35,63,77,91,119,175)):
    run(reps)
