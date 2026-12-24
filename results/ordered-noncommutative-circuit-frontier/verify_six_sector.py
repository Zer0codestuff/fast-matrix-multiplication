from fractions import Fraction as F
from itertools import product,permutations
from collections import Counter
import json,random
import crossing
rng=random.Random(479196)
cnt=Counter()
bits=[(1,0,0),(1,1,0),(1,1,1),(0,1,1),(0,0,1),(0,0,0)]
assoc=[1,2,0]
def matchings(V):
    if not V:yield ();return
    a=V[0]
    for b in V[1:]:
        for M in matchings(tuple(i for i in V[1:] if i!=b)):
            yield ((a,b),)+M
def ledger(p,M):
    m=p//3;t=[0]*3;A=[0]*3;I=[0]*3;d=[0]*3
    for i,j in M:
        a,b=i//m,j//m;ga,gb=a%3,b%3
        act={assoc[q] for q in range(3) if bits[a][q]!=bits[b][q]}
        if (b-a)%6==3:
            assert ga==gb and act==set(range(3));t[ga]+=1
        elif a==b:
            assert not act;I[ga]+=1
        elif (b-a)%6 in (1,5):
            z=({0,1,2}-{ga,gb}).pop()
            assert act=={z};A[z]+=1
        else:assert act=={ga,gb}
        if (b-a)%6!=3:
            for g in act:d[g]+=1
    assert all(x<=m for x in t)
    b=[2*m-x for x in d]
    assert b==[2*t[i]+2*I[i]+sum(A)-2*A[i] for i in range(3)]
    return t,A,I,b
def verify(t,A,I,b):
    P=sum(t);rad=4*sum(x*x for x in t)
    if max(b)>=P:cnt['direct']+=1;return
    if sum(max(0,x)**2 for x in b)>=rad:cnt['sphere']+=1;return
    i=max(range(3),key=lambda j:A[j]);a=2*A[i]-sum(A);delta=2*t[i]-P
    assert a>0 and delta>0 and delta<a and 3*a<4*delta,(t,A,I,b,a,delta)
    q=2*delta-a
    assert 0<q<=t[i]
    tt=t[:];tt[i]-=q;bb=[x-q for x in b]
    assert all(x>=0 for x in bb)
    assert sum(x*x for x in bb)>=4*sum(x*x for x in tt)
    cnt['reserved']+=1
for M in matchings(tuple(range(12))):
    t,A,I,b=ledger(6,M);verify(t,A,I,b);cnt['actual_matchings']+=1
for p in (12,18,24,30,60,120):
    for _ in range(150):
        v=list(range(2*p));rng.shuffle(v)
        M=tuple(tuple(sorted(v[i:i+2])) for i in range(0,len(v),2))
        t,A,I,b=ledger(p,M);verify(t,A,I,b);cnt['actual_matchings']+=1
# Exact stress even on aggregate vectors independent of a feasible matching.
for t in product(range(9),repeat=3):
    for A in [(a,0,0) for a in range(25)]+[(0,a,0) for a in range(25)]+[(0,0,a) for a in range(25)]+[(rng.randrange(20),rng.randrange(20),rng.randrange(20)) for j in range(9)]:
        I=[0,0,0];b=[2*t[i]+sum(A)-2*A[i] for i in range(3)]
        verify(list(t),list(A),I,b);cnt['aggregate_ledgers']+=1
def basis(v,a):
    D={(i,):tuple(int(i==j) for j in range(a)) for i in range(a)}
    return (2*v,),D,(2*v+1,),D,a
for sizes in [(2,2,2,1),(2,1,3,1)]:
    banks=[basis(v,a) for v,a in enumerate(sizes)]
    hist=[]
    for i,F0 in enumerate(crossing.crossing(sizes[0],sizes[1])):
        for j,F1 in enumerate(crossing.crossing(sizes[2],sizes[3])):
            b0=(i+j)%2
            X=crossing.merge(banks[0],banks[1],F0,b0);Y=crossing.merge(banks[2],banks[3],F1,b0)
            for k,F2 in enumerate(crossing.crossing(X[-1],Y[-1])):
                b1=(i+j+k)%2 if not b0 else 0
                w=b0+2*b1;assert w in (0,1,2)
                Z=crossing.merge(X,Y,F2,b1);hist.append(Z)
    for idx in product(*(range(a) for a in sizes for _ in (0,1))):
        target=1
        for v in range(4):target*=idx[2*v]==idx[2*v+1]
        value=0;offs=0
        for le,L,re,R,r in hist:
            a=L[tuple(idx[i] for i in le)];b=R[tuple(idx[i] for i in re)]
            c=sum(x*y for x,y in zip(a,b));value+=c
            if c and not target:offs+=1
        assert value==target
        cnt['literal_walsh_coefficients']+=1;cnt['offsupport_cancellations']+=offs
assert cnt['offsupport_cancellations']>0 and cnt['reserved']>0
print(json.dumps(dict(cnt),sort_keys=True,indent=2))
