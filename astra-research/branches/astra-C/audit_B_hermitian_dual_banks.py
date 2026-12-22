"""Independent finite-field partition/norm/ledger audit; no evaluation of tape."""
from collections import Counter
from itertools import product
from math import isqrt

def run(p,P,check_turns=True):
    L=len(P);q=p**L;r=isqrt(q);assert r*r==q
    V=[[x//p**i%p for i in range(L)] for x in range(q)]
    def f(a):return sum((x%p)*p**i for i,x in enumerate(a))
    A=[[f([x+y for x,y in zip(V[i],V[j])]) for j in range(q)] for i in range(q)]
    neg=[f([-x for x in v]) for v in V]
    def d(a,b):return A[a][neg[b]]
    def mul(i,j):
        W=[0]*(2*L-1)
        for a,b in product(range(L),repeat=2):W[a+b]+=V[i][a]*V[j][b]
        for a in range(2*L-2,L-1,-1):
            for j,s in enumerate(P):W[a-L+j]-=W[a]*s
        return f(W[:L])
    M=[[mul(i,j) for j in range(q)] for i in range(q)]
    assert all(1 in M[i] for i in range(1,q))
    def pw(a,e):
        t=1
        while e:
            if e&1:t=M[t][a]
            a=M[a][a];e>>=1
        return t
    bar=[pw(a,r) for a in range(q)]
    t=[neg[x] for x in bar]
    norm=[M[a][bar[a]] for a in range(q)]
    tr=[A[a][bar[a]] for a in range(q)]
    assert all(t[t[a]]==a for a in range(q))
    assert Counter(norm)[0]==1
    assert all(n==0 or length==r+1 for n,length in Counter(norm).items()) and len(set(norm))==r
    assert all(bar[n]==n for n in norm)
    pairs={(a,b):{norm[d(a,c)] for c in range(a+1,q)} for a,b in product(range(q),repeat=2)}
    flags=bytearray(q**3)
    for a,b in product(range(q),repeat=2):
        flags[(a*q+b)*q+t[a]]=1
    npaths=0;K=set()
    C=Counter()
    for a,c in product(range(q),repeat=2):
        if a>=c:continue
        x,w=t[c],t[a]; normgap=norm[d(a,c)]
        assert normgap
        for b in range(q):
            y=A[M[a][x]][b];e=A[y][norm[x]];v=A[M[c][w]][e]
            assert y==A[M[c][x]][e] and d(v,A[M[a][w]][b])==normgap
            T=neg[A[tr[y]][norm[x]]];U=d(norm[a],tr[b])
            assert d(U,T)==normgap and v==d(neg[bar[b]],T)
            assert d(norm[c],tr[e])==T and neg[A[tr[v]][norm[w]]]==d(T,normgap)
            z0=(a*q+b)*q+x;z1=(c*q+e)*q+x;z2=(c*q+e)*q+w
            assert not flags[z0] and flags[z1] and not flags[z2]
            flags[z0]=flags[z2]=1;npaths+=1
            K.add((a,b,normgap,w,v))
            C[c,e]+=1
            if check_turns:
                def pmap(a,b,x,y):
                    H=neg[A[tr[y]][norm[x]]]
                    return t[x],d(neg[bar[y]],H),t[a],d(neg[bar[b]],H)
                assert pmap(a,b,x,y)==(c,e,w,v)
                assert pmap(*pmap(a,b,x,y))==(a,A[b][normgap],x,A[y][normgap])
    assert sum(flags)==q**3 and len(K)==sum(map(len,pairs.values()))
    assert npaths==q*q*(q-1)//2 and all(C[c,e]==c for c,e in product(range(q),repeat=2))
    baseline=None
    gates=3*npaths+2*q*q+2*len(K)
    if p==3:
        baseline=11*((q**3-q*q)//6)+2*q*q
    print("q",q,"primitive x order",next(j for j in range(1,q) if pw(p,j)==1),"all incidences",sum(flags),
          "central",q*q,"terminal",len(K),"paths",npaths,"cost",gates,"old",baseline,
          "norm profile",dict(Counter(Counter(norm).values())))
for case in ((2,(1,1)),(2,(1,1,0,0)),(3,(1,0)),(3,(2,1,0,0))):run(*case)
