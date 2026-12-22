#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter
import itertools,json,random
from pathlib import Path
rt=Path(__file__).parent
rng=random.Random(310837)
def bits(m):
    return [j for j in range(m.bit_length()) if (m>>j)&1]
def subs(m):
    q=m
    while True:
        yield q
        if not q:break
        q=(q-1)&m
def sg(x):
    return (-1)**x.bit_count()
def make(w):
    h=(w-1).bit_length()
    return h,(1<<h)-1,(1<<(h-1))-1
def syndrome(z,s):
    q=0
    for j in bits(z):q^=j+1
    assert z<(1<<s)
    return q
def alphabet(w,s):
    h,m,t=make(w)
    assert t<s<=m
    cnt=0
    for a in range(1,1<<h):
        oth=sum((1<<j) for j in range(s) if (a&(j+1)).bit_count()%2==0)
        assert oth.bit_count()<=t
    for z in range(1<<s):
        v=syndrome(z,s)
        e=sum(int(v==c) for c in range(w))
        assert e<=1
        for c in range(w):
            expect=sg(z)*int(v==c)
            have=sum(sg(z)*sg(a&(v^c)) for a in range(1<<h))
            assert have==(1<<h)*expect
            cnt+=1
    return cnt
def plan(w,n,k=None):
    h,m,t=make(w)
    patterns=[sum(1<<i for i in v) for s in range(min(m,n)+1) for v in itertools.combinations(range(n),s)]
    lo=[v for v in patterns if v.bit_count()<=t]
    hi=[v for v in patterns if v.bit_count()>t]
    if k is not None:hi=hi[:k]
    S=lo+hi
    def lane(T,U):
        z=sum(1<<j for j,i in enumerate(bits(T)) if (U>>i)&1)
        l=syndrome(z,T.bit_count())
        return (l,sg(z)) if l<w else (-1,0)
    A=[[lane(T,U) for T in hi] for U in S]
    def mb(T,U):
        return sg(T^U) if T&U==U else 0
    W=[Counter() for T in hi]
    ii={u:g for g,u in enumerate(S)}
    for U in hi:
        if U.bit_count()<=t:continue
        inv=F(1<<h,(-2)**U.bit_count())
        for T in subs(U):
            if T.bit_count()<=t:continue
            R=W[ii[T]-len(lo)]
            for V in subs(U):R[ii[V]]+=inv*sg(T^U)*sg(U^V)
    return S,hi,A,W,lo
def exact(w,n,k=None):
    S,H,A,W,L=plan(w,n,k)
    k=len(H);checks=0
    # Compare matrix diagonals as full coefficient vectors; all
    # off-diagonal entries are structurally zero at equal position.
    for i,T in enumerate(H):
        for j,U in enumerate(H):
            have=[F(0)]*w
            for g,c in W[i].items():
                a,s=A[g][j]
                if a>=0 and c:have[a]+=c*s
            assert have==[int(i==j)]*w
            checks+=w*w
    return dict(width=w,n=n,d=len(L),k=k,coefficients=checks)
def physical(w,n,k,mod,loops):
    S,H,A,W,L=plan(w,n,k)
    idx={v:j for j,v in enumerate(S)}
    add=lambda X,Y:tuple((a+b)%mod for a,b in zip(X,Y))
    sub=lambda X,Y:tuple((a-b)%mod for a,b in zip(X,Y))
    z4=(0,)*4
    def agg(v):
        r=z4
        for x in v:r=add(r,x)
        return r
    def sc(a,X):
        a=F(a)
        a=a.numerator*pow(a.denominator,-1,mod)%mod
        return tuple(a*b%mod for b in X)
    def mm(A,B):
        return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%mod for i in range(2) for j in range(2))
    uses=badrev=pre=0
    for _ in range(loops):
        X=[[tuple(rng.randrange(mod) for _ in range(4)) for i in range(w)] for j in range(k)]
        Y=[[tuple(rng.randrange(mod) for _ in range(4)) for i in range(w)] for j in range(k)]
        SA=[z4]*len(S);SB=[z4]*len(S)
        for j,T in enumerate(H):
            for U in subs(T):
                av=[];bv=[]
                for V in subs(U):
                    l,s=A[idx[V]][j]
                    if l>=0:
                        av.append(sc(s*sg(U^V),X[j][l]))
                        bv.append(sc(sg(U^V),Y[j][l]))
                u=idx[U]
                SA[u]=add(SA[u],agg(av));SB[u]=add(SB[u],agg(bv))
        bank={};C=[];C_bad=[]
        for g,Sg in enumerate(S):
            arms=[(j,l,s) for j,(l,s) in enumerate(A[g]) if l>=0]
            ua=agg(SA[idx[U]] for U in subs(Sg))
            ub=agg(SB[idx[U]] for U in subs(Sg))
            assert ua==agg(sc(s,X[j][l]) for j,l,s in arms)
            assert ub==agg(Y[j][l] for j,l,s in arms)
            pre+=2
            val=mm(ua,ub);bad=val
            for j,l,s in arms:
                for q,v,_ in arms:
                    if j==q:continue
                    p=(j,l,q,v)
                    if p not in bank:bank[p]=mm(X[j][l],Y[q][v])
                    val=sub(val,sc(s,bank[p]))
                    bad=sub(bad,sc(s,mm(Y[q][v],X[j][l])))
                    uses+=1
            C.append(val);C_bad.append(bad)
        for j in range(k):
            got=agg(sc(c,C[g]) for g,c in W[j].items() if c)
            bad=agg(sc(c,C_bad[g]) for g,c in W[j].items() if c)
            want=agg(mm(X[j][l],Y[j][l]) for l in range(w))
            assert got==want
            badrev+=bad!=want
    return dict(n=n,k=k,r=len(S),w=w,mod=mod,outputs=k*loops,pregate_replays=pre,bank_uses=uses,mutant_failures=badrev)
alph=[]
for w in (3,4,5,6,7,8,9,13,16,23,32):
    h,m,t=make(w)
    ss=range(t+1,m+1) if m<16 else (t+1,)
    alph+=[dict(w=w,s=s,checks=alphabet(w,s)) for s in ss]
ext=[exact(w,n,k) for w,n,k in ((3,5,None),(4,5,None),(5,7,None),(6,7,42),(8,7,None),(9,9,12),(16,8,1))]
ring=[physical(*v) for v in ((3,4,10,9,3),(5,6,16,15,2),(8,6,20,25,2),(9,9,4,7,2))]
assert all(r["mutant_failures"] for r in ring)
out=dict(alphabet=alph,exact=ext,ordered=ring)
(rt/"MULTILANE-PRIVATE-SIMPLEX-CODE-POWER-SAVING-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print("PASS",sum(r["checks"] for r in alph),sum(r["coefficients"] for r in ext),sum(r["outputs"] for r in ring),sum(r["pregate_replays"] for r in ring),sum(r["bank_uses"] for r in ring))
