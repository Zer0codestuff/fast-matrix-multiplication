"""Replay literal trace-paired Brent coefficients at sharp native precision."""
from itertools import product
import json


def pole(q, r):
    a = q + 1
    z = 0
    while a <= r - 1:
        z += (r - 1) // a
        a *= q
    return z


def fixture(q, f, a, m):
    d = len(f) - 1
    r = a*d + (m-1)*(d-1)
    H0 = pole(q, r)
    H = a - 1 + H0
    L = H + 1
    # Exact truncated scalar series; binary specialization uses bit vectors.
    if q == 2:
        MASK = (1 << L) - 1
        def pack(xs):
            return sum((x & 1) << i for i,x in enumerate(xs[:L]))
        def unpack(a):
            return [(a >> i) & 1 for i in range(L)]
        def add(a,b):
            return a ^ b
        def mul(a,b):
            c = 0
            while b:
                w = b & -b
                c ^= a << (w.bit_length()-1)
                b ^= w
            return c & MASK
    else:
        def pack(xs):
            return tuple(x % q for x in (list(xs)+[0]*L)[:L])
        def unpack(a):
            return list(a)
        def add(a,b):
            return tuple((x+y) % q for x,y in zip(a,b))
        def mul(a,b):
            return tuple(sum(a[i]*b[j-i] for i in range(j+1)) % q for j in range(L))
    def c(x):
        return pack([x])
    Z,O=c(0),c(1)
    def tpow(j):
        return pack([0]*j+[1])
    def neg(a):
        return pack([-x for x in unpack(a)])
    def pw(a,n):
        b=O
        for _ in range(n):
            b=mul(b,a)
        return b
    def inv(a):
        A=unpack(a)
        b=[pow(A[0],-1,q)]
        for j in range(1,L):
            b.append(-b[0]*sum(A[i]*b[j-i] for i in range(1,j+1)) % q)
        B=pack(b)
        assert mul(a,B)==O
        return B
    def emul(A,B):
        C=[Z]*(2*d-1)
        for i,x in enumerate(A):
            for j,y in enumerate(B):
                C[i+j]=add(C[i+j],mul(x,y))
        for i in range(2*d-2,d-1,-1):
            for j in range(d):
                C[i-d+j]=add(C[i-d+j],mul(c(-f[j]),C[i]))
        return tuple(C[:d])
    def e_powers(n):
        U=(O,)+(Z,)*(d-1)
        T=(Z,O)+(Z,)*(d-2)
        P=[U]
        for _ in range(n):
            P.append(emul(P[-1],T))
        return P
    basis=e_powers((m+1)*(d-1))

    def node(i):
        a,b=i%(q+1),i//(q+1)
        tail=[0]
        for _ in range(L):
            tail.append(b%q)
            b//=q
        if a<q:
            return [a]+tail[1:], [1]+[0]*L
        # Choose a nonzero v_i even for the first infinity-chart leaf.
        if not any(tail):
            tail[-1]=1
        return [1]+[0]*L,tail
    UV=[node(i) for i in range(r)]
    P=tuple(c(-ep) for ep in (1,)+(0,)*(d-1))
    for u,v in UV:
        P=emul(P,(neg(pack(u)),pack(v))+(Z,)*(d-2))
    recode=[emul(P,V) for V in basis[:d]]      # -P(theta) theta^j

    def wedge(U,V,A,B):
        return [sum(U[i]*B[j-i]-V[i]*A[j-i] for i in range(j+1)) % q
                for j in range(L+1)]
    lanes=[]
    all_h=[]
    for i,(U,V) in enumerate(UV):
        u,v=pack(U),pack(V)
        D=O
        d0=0
        for j,(A,B) in enumerate(UV):
            if j==i:
                continue
            W=wedge(U,V,A,B)
            e=next(k for k,x in enumerate(W) if x)
            d0+=e
            D=mul(D,pack(W[e:]))
        all_h.append(d0)
        F=Z
        for j,fj in enumerate(f):
            F=add(F,mul(c(fj),mul(pw(u,j),pw(v,d-j))))
        Delta=mul(tpow(1),mul(pw(v,d),inv(F)))
        fact=mul(mul(pw(F,a-2),inv(D)),tpow(H0-d0))
        E=[mul(pw(u,j),pw(v,d-1-j)) for j in range(d)]
        C=[]
        for V0 in recode:
            z=Z
            for x,y in zip(E,V0):
                z=add(z,mul(x,y))
            C.append(z)
        N=[mul(pw(Delta,j),x) for j in range(a) for x in E]
        P0=[mul(pw(Delta,j),x) for j in range(a) for x in C]
        lanes.append((fact,P0,N))
    assert max(all_h)==H0
    nonzero=0
    for js in product(range(a*d),repeat=m+1):
        got=Z
        for weight,P0,PN in lanes:
            s=mul(weight,P0[js[0]])
            for j in js[1:]:
                s=mul(s,PN[j])
            got=add(got,s)
        if sum(j//d for j in js)==a-1:
            expected=mul(tpow(H),c(unpack(basis[sum(j%d for j in js)][-1])[0]))
        else:
            expected=Z
        assert got==expected
        nonzero+=int(got!=Z)
    return dict(q=q,d=d,a=a,m=m,width=r,pole=H,
                ordered_coefficients=(a*d)**(m+1),nonzero=nonzero)


print(json.dumps({
    "thickened_approximation_fixtures":[
        fixture(q,f,a,m) for q,f,a,m in (
            (2,(1,1,1),2,2),(2,(1,1,1),4,2),
            (2,(1,1,0,1),3,3),(2,(1,1,0,0,1),2,2),
            (3,(1,0,1),3,2),(3,(1,2,0,1),2,2))],
},sort_keys=True,indent=2))
