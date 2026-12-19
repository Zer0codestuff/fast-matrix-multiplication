"""Independent, exact tests of block identities and balanced native nodes."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
import json
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.parent/'double-floor'))
from conditioning import mm, add, scale, eye  # noqa: E402


def det(a):
    a=[[F(x) for x in row] for row in a]
    v=F(1)
    for k in range(len(a)):
        i=next((i for i in range(k,len(a)) if a[i][k]),None)
        if i is None:
            return F(0)
        if i!=k:
            a[i],a[k]=a[k],a[i]
            v=-v
        p=a[k][k]
        v*=p
        for i in range(k+1,len(a)):
            t=a[i][k]/p
            a[i][k:]=[x-t*y for x,y in zip(a[i][k:],a[k][k:])]
    return v


def hstack(*blocks):
    return [sum((row for row in rs),[]) for rs in zip(*blocks)]


def blocks(D,s,seed):
    rng=Random(seed)
    h=D*s
    r=h+s
    A=[[rng.randrange(-5,6) for _ in range(s)] for _ in range(h)]
    B=[[rng.randrange(-5,6) for _ in range(h)] for _ in range(s)]
    P=hstack(eye(h),A)
    Q=add(eye(h),mm(A,B),-1)+B
    Z=scale(A,-1)+eye(s)
    W=hstack(scale(B,-1),add(eye(s),mm(B,A),-1))
    vals=list(range(2,D+3))
    T=[[vals[i//s]*int(i==j) for j in range(r)] for i in range(r)]
    M=mm(mm(P,T),Q)
    U=mm(mm(P,T),Z)
    V=mm(mm(W,T),Q)
    assert mm(P,Q)==eye(h) and mm(Z,W)==add(eye(r),mm(Q,P),-1)
    Cs=[]
    Vand=1
    for i,di in enumerate(vals):
        sl=slice(i*s,(i+1)*s)
        Wi=[row[sl] for row in W]
        Zi=Z[sl]
        Pi=[row[sl] for row in P]
        Qi=Q[sl]
        Cs.append(mm(Wi,Zi))
        R=add(scale(eye(h),di),M,-1)
        assert mm(R,Pi)==mm(U,Wi)
        assert mm(Qi,R)==mm(Zi,V)
        prod=1
        for j,dj in enumerate(vals):
            if i!=j:
                prod*=di-dj
                if i<j:
                    Vand*=dj-di
        assert det(Cs[-1])*prod**s==det(R)
    for x in (-7,0,D+5):
        S=scale(eye(s),0)
        for i in range(D+1):
            prod=1
            for j,dj in enumerate(vals):
                if i!=j:
                    prod*=x-dj
            S=add(S,scale(Cs[i],prod))
        assert det(S)==det(add(scale(eye(h),x),M,-1))
    cm,em=Z,W
    C,E=Z[:],W[:]
    for _ in range(D):
        cm,em=mm(T,cm),mm(em,T)
        C,E=hstack(C,cm),E+em
    cm,em=U,V
    C0,E0=U[:],V[:]
    for _ in range(D-1):
        cm,em=mm(M,cm),mm(em,M)
        C0,E0=hstack(C0,cm),E0+em
    dc=det(C)*det(E)
    prod=Vand**(2*s)
    for X in Cs:
        prod*=det(X)
    assert dc==prod==det(C0)*det(E0)
    return 3+D+1+2


class Field:
    def __init__(self,q):
        self.q=q
    def add(self,a,b):
        return a^b if self.q==4 else (a+b)%self.q
    def neg(self,a):
        return a if self.q==4 else (-a)%self.q
    def mul(self,a,b):
        if self.q!=4:
            return a*b%self.q
        out=0
        while b:
            if b&1:
                out^=a
            a<<=1
            if a&4:
                a^=7
            b>>=1
        return out
    def plus(self,A,B,sgn=1):
        X=dict(A)
        for j,b in B.items():
            X[j]=self.add(X.get(j,0),b if sgn==1 else self.neg(b))
        return {j:b for j,b in X.items() if b}
    def times(self,A,B):
        X={}
        for i,a in A.items():
            for j,b in B.items():
                X[i+j]=self.add(X.get(i+j,0),self.mul(a,b))
        return {j:b for j,b in X.items() if b}


def trim_contexts(D,n,bs):
    contexts=[[] for _ in range(n)]
    cur=0
    for i,b in enumerate(bs):
        for _ in range(min(b,D*n-cur)):
            contexts[cur%n].append(i)
            cur+=1
    assert cur==D*n and all(len(set(g))==len(g)==D for g in contexts)
    assert set(range(D+1))=={next(i for i in range(D+1) if i not in g) for g in contexts}
    return contexts


def nodes(q,D,k):
    vals=[]
    for i in range(D+1):
        digits={}
        j=k
        while i:
            i,c=divmod(i,q)
            if c:
                digits[j]=c
            j+=1
        vals.append(digits)
    return vals


def phase(q,D,n,bs,k):
    Fq=Field(q)
    xs=nodes(q,D,k)
    counts=0
    poles=[0]*(D+1)
    for ctx in trim_contexts(D,n,bs):
        common={0:1}
        pairs=list(combinations(ctx,2))
        diffs={(i,j):Fq.plus(xs[i],xs[j],-1) for i,j in pairs}
        for v in diffs.values():
            common=Fq.times(common,v)
        v=min(common)
        weights={}
        powers={}
        for a,i in enumerate(ctx):
            w={0:1 if a%2==0 else Fq.neg(1)}
            for pair,diff in diffs.items():
                if i not in pair:
                    w=Fq.times(w,diff)
            weights[i]=w
            poles[i]=max(poles[i],v-min(w))
            powers[i]=[{0:1}]
            for _ in range(2*D-2):
                powers[i].append(Fq.times(powers[i][-1],xs[i]))
        for z in range(2*D-1):
            num={}
            for i in ctx:
                num=Fq.plus(num,Fq.times(weights[i],powers[i][z]))
            if z==D-1:
                num=Fq.plus(num,common,-1)
            assert not num or min(num)>=v+k
            counts+=1
    penalty=0
    x=D
    while x:
        x//=q
        penalty+=x
    assert max(poles)==(D-1)*k+penalty
    per_term=[]
    for i in range(D+1):
        coll=sum(min(Fq.plus(xs[i],xs[j],-1))-k for j in range(D+1) if j!=i)
        per_term.append((D-1)*k+coll)
    assert poles==per_term
    return counts,poles


def main():
    report={"block_identity_checks":sum(blocks(d,s,219+d*17+s) for d in range(2,5) for s in range(1,4)),
            "cleared_moments_by_field":{},"sample":{}}
    for q in (2,3,4,5,7,11):
        cnt=0
        for d in range(2,8):
            for k in (1,2,5):
                n=d+1
                checks,pp=phase(q,d,n,[d]*(d+1),k)
                cnt+=checks
                n=d+4
                # The first width is n−4, all others n−1:
                # saturated with Σ b_i = Dn and, separately, slack by one.
                bs=[d]+[n-1]*d
                for widths in (bs,[d+1]+bs[1:]):
                    checks,pp=phase(q,d,n,widths,k)
                    cnt+=checks
                if d==5 and k==1:
                    report["sample"][str(q)]=pp
        report["cleared_moments_by_field"][str(q)]=cnt
    report["cleared_moments_total"]=sum(report["cleared_moments_by_field"].values())
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
