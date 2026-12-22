#!/usr/bin/env python3
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import json

# (lowest nonzero signed-magnitude bit index, highest-bit offset), or None.


def arcs(X,Y):
    n=len(X[0])
    out=[]
    for a,b in product(range(n),repeat=2):
        for kind,bank in enumerate((X,Y)):
            if not kind:
                z=[B[0]-A[0]-A[1] for v in bank if (A:=v[a]) is not None
                   and (B:=v[b]) is not None]
            else:
                z=[A[0]-B[0]-B[1] for v in bank if (A:=v[a]) is not None
                   and (B:=v[b]) is not None]
            if z:
                out.append((a,b,kind,min(z)))
    return out


def signature(n, edges, max_length=None):
    if max_length is None:
        max_length=n
    out={}
    for source in range(n):
        S={(source,0):0}
        for t in range(1,max_length+1):
            N={}
            for u,v,kind,weight in edges:
                for r in range(t):
                    if (u,r) in S:
                        p=(v,r+(not kind))
                        v0=S[(u,r)]+weight
                        N[p]=min(v0,N.get(p,v0))
            S=N
            for (v,r),c in S.items():
                if v==source:
                    p=(r,t-r)
                    out[p]=min(c,out.get(p,c))
    return out


def interval(C,W):
    L,H=0,W
    for (r,s),c in C.items():
        t=r-s
        v=-c-s*W
        if t==0:
            if v>0:
                return None
        elif t>0:
            L=max(L,-((-v)//t))
        else:
            H=min(H,v//t)
    return (L,H) if L<=H else None


def optimal(n, edges, max_length=None):
    C=signature(n,edges,max_length)
    W=0
    while interval(C,W) is None:
        W+=1
    A=interval(C,W)[0]
    return W,A,W-A


def shortest(n,edges,A,B):
    h=[0]*n
    for _ in range(n):
        new=h[:]
        for u,v,kind,weight in edges:
            new[v]=min(new[v],h[u]+weight+(B if kind else A))
        if new==h:
            return h
        h=new
    return None


def widths(X,Y,h):
    out=[]
    for sign,bank in [(1,X),(-1,Y)]:
        W=0
        for row in bank:
            a=[(t-sign*x,t-sgn*x+length) for x,v in zip(h,row)
               if v is not None for t,length in [v] for sgn in [sign]]
            if a:
                W=max(W,max(u for _,u in a)-min(l for l,_ in a))
        out.append(W)
    return out


def random_test():
    r=Random(2291)
    count=Counter()
    for trial in range(250):
        n=r.choice((1,2,3))
        X=[[None if r.random()<0.26 else (r.randint(-3,3),r.randint(0,3))
            for _ in range(n)] for _ in range(r.randint(1,4))]
        Y=[[None if r.random()<0.26 else (r.randint(-3,3),r.randint(0,3))
            for _ in range(n)] for _ in range(r.randint(1,4))]
        C=arcs(X,Y)
        W,A,B=optimal(n,C)
        h=shortest(n,C,A,B)
        assert h is not None and widths(X,Y,h)==[A,B]
        for old_A in range(W):
            assert shortest(n,C,old_A,W-1-old_A) is None
            count['infeasible_budget_splits']+=1
        # Independently brute all gauge differences in a box; it contains the optimum recovered above.
        diameter=max(4,max(h)-min(h))
        mw=min(sum(widths(X,Y,[0]+list(z))) for z in product(range(-diameter,diameter+1),repeat=n-1))
        assert mw==W
        count['integer_optima']+=1
        count['strict_asymmetric_improvements']+=2*max(0,max((-c+r+s-1)//(r+s)
            for (r,s),c in signature(n,C).items()))>W if C else 0
    return dict(count)


def long_test():
    out=[]
    for n in range(3,10):
        H=n-1
        X=[]
        for i in range(n):
            shifts=[0]
            for j in range(n-1):
                shifts.append(shifts[-1]+(H if i!=j else -H*(n-1)))
            X.append([(x,0) for x in shifts])
        Y=[[(0,0)]*n]
        C=arcs(X,Y)
        F=signature(n,C)
        S=signature(n,C,n-1)
        def spread(M):
            return max((-c+r+s-1)//(r+s) for (r,s),c in M.items())
        assert spread(F)==H*(n-1)>spread(S)
        out.append([n,spread(F),spread(S)])
    return out


def exact_signed_fixture():
    n=6
    D=39000
    hs=[-4*D,D,-2*D,3*D,-D,0]
    AA=[]; BB=[]
    X=[]; Y=[]
    r=Random(5149)
    for k in range(9):
        R=[]; Q=[]; A=[]; B=[]
        for l,h in enumerate(hs):
            a=r.randint(-11,11)*2+1; b=r.randint(-11,11)*2+1
            u=r.randint(0,4)+D*k+h; v=r.randint(0,6)-D*k-h
            R.append((u,abs(a).bit_length()-1)); Q.append((v,abs(b).bit_length()-1))
            A.append((a,u));B.append((b,v))
        X.append(R);Y.append(Q);AA.append(A);BB.append(B)
    C=arcs(X,Y)
    W,A,B=optimal(n,C)
    V=W+2+(2*n).bit_length()+2
    P=1<<V
    h=shortest(n,C,A,B)
    assert h and W<=19
    r=[min(d[0]-z for d,z in zip(k,h)) for k in X]
    c=[min(d[0]+z for d,z in zip(k,h)) for k in Y]
    checks=0
    for i,j in product(range(len(X)),range(len(Y))):
        x=[m<<(e-r[i]-z) for (m,e),z in zip(AA[i],h)]
        y=[m<<(e-c[j]+z) for (m,e),z in zip(BB[j],h)]
        got=sum(u*v for u,v in zip(x,y))%P
        got=got-P if got>=P//2 else got
        exps=[u+v for (_,u),(_,v) in zip(AA[i],BB[j])]
        e0=min(r[i]+c[j],*exps)
        target=sum((a*b)<<(e-e0) for (a,_),(b,_),e in zip(AA[i],BB[j],exps))
        assert got<<(r[i]+c[j]-e0)==target
        checks+=1
    return dict(exact_physical_dots=checks,raw_abs_max_exponent=max(abs(d) for rows in (AA,BB) for row in rows for _,d in row),modulus_bits=V,W=W,A=A,B=B)


if __name__=="__main__":
    report=dict(random=random_test(),long_cycles=long_test(),exact_wide_gauge=exact_signed_fixture())
    out=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("MASKED-FLOAT-OPTIMAL-DIAGONAL-EXPONENT-GAUGE-REPLAY.json").write_text(out)
    print(out,end="")
