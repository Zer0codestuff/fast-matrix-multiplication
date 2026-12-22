#!/usr/bin/env python3
"""Finite replay. Uses schoolbook polynomials, not the fast asymptotic backend."""
from collections import Counter
import json
from pathlib import Path
from random import Random

P=(1<<61)-1
RNG=Random(89245)
CAP=100003
SHIFT=CAP+1


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(a,b,scale=1):
    return trim([((a[i] if i<len(a) else 0)+scale*(b[i] if i<len(b) else 0))%P
                 for i in range(max(len(a),len(b)))])


def mult(a,b):
    if not a or not b:
        return []
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]=(out[i+j]+x*y)%P
    return trim(out)


def divmod_poly(a,b):
    a=trim(a[:])
    assert b and b[-1]
    result=[0]*max(0,len(a)-len(b)+1)
    iv=pow(b[-1],-1,P)
    while len(a)>=len(b):
        j=len(a)-len(b)
        x=a[-1]*iv%P
        result[j]=x
        for i,z in enumerate(b):
            a[j+i]=(a[j+i]-x*z)%P
        trim(a)
    return trim(result),a


def gcd(a,b):
    while b:
        a,b=b,divmod_poly(a,b)[1]
    return [v*pow(a[-1],-1,P)%P for v in a] if a else []


def power(a,k,m):
    r=[1]
    while k:
        if k&1:
            r=divmod_poly(mult(r,a),m)[1]
        a=divmod_poly(mult(a,a),m)[1]
        k>>=1
    return r


def roots(f):
    if len(f)==2:
        return [(-f[0]*pow(f[1],-1,P))%P]
    while True:
        coeff=[RNG.randrange(P) for _ in range(len(f)-1)]
        a=gcd(f,add(power(coeff,(P-1)//2,f),[1],-1))
        if 1<len(a)<len(f):
            b,r=divmod_poly(f,a)
            assert not r
            return roots(a)+roots(b)


def valore(f,x):
    r=0
    for v in f[::-1]:
        r=(r*x+v)%P
    return r


def recur(s):
    C,B,L,m,b=[1],[1],0,1,1
    for n,v in enumerate(s):
        d=(v+sum(C[j]*s[n-j] for j in range(1,len(C))))%P
        if not d:
            m+=1
            continue
        old=C[:]
        C=add(C,[0]*m+B,-d*pow(b,-1,P))
        if 2*L<=n:
            L,B,b,m=n+1-L,old,d,1
        else:
            m+=1
    return C,L


def recover(m,k):
    C,L=recur(m)
    if L>k or len(C)!=L+1:
        return None
    if not L:
        return {} if not any(m) else None
    assert C[0]==1
    A=mult(C,list(m))[:2*k]
    if any(A[L:]) or add(power([0,1],P,C),divmod_poly([0,1],C)[1],-1):
        return None
    out={}
    D=[j*c%P for j,c in enumerate(C) if j]
    for v in roots(C):
        if not v:
            return None
        d=pow(v,-1,P)
        if not 2<=d<=4*CAP+2:
            return None
        b=-d*valore(A[:L],v)*pow(valore(D,v),-1,P)%P
        if not b:
            return None
        out[d-2*SHIFT]=b-P if b>P//2 else b
    return out


def series(m,u,degree):
    x=[m%P]
    for j in range(1,degree):
        x.append(x[-1]*(u+SHIFT)*pow(j,-1,P)%P)
    return x


def direct_modal_moments(A,B,k):
    degree=2*k
    out=[0]*degree
    for (a,e),(b,f) in zip(A,B):
        v=mult(series(a,e,degree),series(b,f,degree))[:degree]
        for j,x in enumerate(v):
            out[j]=(out[j]+x)%P
    F=1
    for j in range(degree):
        if j:
            F=F*j%P
        out[j]=out[j]*F%P
    return out


def expected(A,B):
    x=Counter()
    for (a,e),(b,f) in zip(A,B):
        x[e+f]+=a*b
    return {i:c for i,c in x.items() if c}


def raw_moments(C,k):
    return [sum(c*pow(d+2*SHIFT,j,P) for d,c in C.items())%P for j in range(2*k)]


def fp_sparse(C,p,without_gap=False):
    B=16
    base=1<<B
    def bank(sgn):
        ans=Counter()
        for d,c in C.items():
            if sgn*c<=0:
                continue
            j,r=divmod(d,B)
            x=abs(c)<<r
            while x:
                ans[j]+=x%base
                x//=base
                j+=1
        ks=sorted(ans)
        carry=0
        out={}
        prev=None
        for k in ks:
            if carry and prev+1<k:
                x,carry=carry,0
                i=prev+1
                while x:
                    assert i<k  # fixture counts ensure carry fits in any empty gap
                    if x%base:
                        out[i]=x%base
                    x//=base
                    i+=1
            q,r=divmod(ans[k]+carry,base)
            if r:
                out[k]=r
            carry=q
            prev=k
        while carry:
            prev+=1
            carry,r=divmod(carry,base)
            if r:
                out[prev]=r
        return out
    L,R=bank(1),bank(-1)
    marks=sorted(L.keys()|R.keys())
    diffs=[k for k in marks if L.get(k,0)!=R.get(k,0)]
    if not diffs:
        return 0,0
    sign=1 if L.get(diffs[-1],0)>R.get(diffs[-1],0) else -1
    if sign<0:
        L,R=R,L
    runs=[]
    borrow=0
    prev=marks[0]-1
    for k in marks:
        if borrow and prev+1<k and not without_gap:
            runs.append((prev+1,k-1,base-1))
        v=L.get(k,0)-R.get(k,0)-borrow
        borrow=int(v<0)
        if v%base:
            runs.append((k,k,v%base))
        prev=k
    assert not borrow and runs
    top=B*runs[-1][1]+runs[-1][2].bit_length()-1
    bottom=B*runs[0][0]+((runs[0][2]&-runs[0][2]).bit_length()-1)
    def bit(i):
        j,r=divmod(i,B)
        for l,h,d in runs:
            if l<=j<=h:
                return d>>r&1
        return 0
    q=0
    for i in range(top,top-p,-1):
        q=q*2+bit(i)
    guard=top-p
    if bit(guard) and (bottom<guard or q&1):
        q+=1
    e=guard+1
    if q==1<<p:
        q//=2
        e+=1
    return sign*q,e


def fp_plain(C,p):
    if not C:
        return 0,0
    e=min(C)
    N=sum(c<<(d-e) for d,c in C.items())
    if not N:
        return 0,0
    sgn=1 if N>0 else -1
    x=abs(N)
    g=x.bit_length()-p
    if g<=0:
        return sgn*(x<<-g),e+g
    q,r=divmod(x,1<<g)
    if r>(1<<(g-1)) or (r==(1<<(g-1)) and q&1):
        q+=1
    if q==1<<p:
        q//=2
        g+=1
    return sgn*q,e+g


def fmul(x,y,d,poly):
    o=0
    while y:
        if y&1:
            o^=x
        y>>=1
        x<<=1
        if x>>d:
            x^=poly
    return o


def polysum(H,T):
    return sum(c*pow(T,i+2*SHIFT,P) for i,c in H.items())%P


def fixture(d,poly,W,mode):
    Q=1<<d
    stage=[RNG.randrange(-80000,80001) for _ in range(W)]
    a0=[RNG.randrange(-10000,10001) for _ in range(Q*Q)]
    b0=[RNG.randrange(-10000,10001) for _ in range(Q*Q)]
    AA=[]; BB=[]
    for i in range(Q*Q):
        A=[];B=[]
        for l in range(W):
            a,b=RNG.choice([-3,-1,0,1,2]),RNG.choice([-3,-1,0,1,2])
            noise=RNG.randint(-70,70) if mode=='mixed' and i%7==0 else l%3
            A.append((a,a0[i]+stage[l]+noise))
            B.append((b,b0[i]-stage[l]+l%2))
        AA.append(A);BB.append(B)
    log=Counter()
    feasible_hist=Counter()
    for a in range(Q):
        for x in range(Q):
            for b in range(Q):
                y=fmul(a,x,d,poly)^b
                A,B=AA[a*Q+b],BB[x*Q+y]
                C=expected(A,B)
                feasible_hist[len(C)]+=1
                log['outputs']+=1
                log['support_less_than_nonzero_terms']+=sum(u*v!=0 for (u,_),(v,_) in zip(A,B))>len(C)
                log['exactly_canceled_exponent_bins']+=len({i+j for (u,i),(v,j) in zip(A,B) if u*v})-len(C)
                for k in (1,2,4,min(8,W),W):
                    m=direct_modal_moments(A,B,k)
                    assert m==raw_moments(C,k)
                    log['moments']+=2*k
                    out=recover(m,k)
                    if len(C)<=k:
                        assert out==C
                        log['exact_recoveries']+=1
                    else:
                        assert out!=C
                        T=RNG.randrange(1,P)
                        assert out is None or polysum(out,T)!=polysum(C,T)
                        log['underbudget_rejections']+=1
                for p in (1,3,7,11,19):
                    assert fp_sparse(C,p)==fp_plain(C,p)
                    log['roundings']+=1
    return dict(Q=Q, width=W, mode=mode, support_hist=dict(feasible_hist), **log)


def directed():
    tested=Counter()
    cases=[
        {80000:1,-80000:-1},
        {80000:-1,-80000:1},
        {80000:1,79992:-1,-80000:1},
        {80000:1,79992:-1,-80000:-1},
        {-80000:1,-80001:1},
        {16:1,0:-65536},
        {1000:65536,1016:-1,-90000:1},
        {3:1,0:1, -99999:1},
        {3:1,0:1, -99999:-1},
        {3:1,0:1},
    ]
    for C in cases:
        for p in (1,2,3,7,11,19):
            v=fp_sparse(C,p)
            assert v==fp_plain(C,p)
            tested['directed_roundings']+=1
            try:
                tested['missing_borrow_runs_falsified']+=fp_sparse(C,p,True)!=v
            except AssertionError:
                tested['missing_borrow_runs_falsified']+=1
    assert tested['missing_borrow_runs_falsified']>0
    return dict(tested)


if __name__=='__main__':
    result=[fixture(2,7,11,'small'),fixture(3,11,13,'mixed'),directed()]
    report=json.dumps(result,sort_keys=True,indent=2)+"\n"
    Path("MASKED-FLOAT-SPARSE-EXPONENT-MOMENT-COMPILER-REPLAY.json").write_text(report)
    print(report,end="")
