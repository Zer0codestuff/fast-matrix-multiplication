from itertools import product, permutations
from pathlib import Path
import random,json

def rank2(rows):
    D={}
    for x in rows:
        while x and x.bit_length() in D:x^=D[x.bit_length()]
        if x:D[x.bit_length()]=x
    return len(D)

def words(n):
    def rec(used,W):
        if len(W)==2*n:
            yield tuple(W);return
        for i in range(n):
            if used[i]<2:
                if i and used[i-1]==0:break
                used[i]+=1;W.append(i)
                yield from rec(used,W)
                used[i]-=1;W.pop()
    yield from rec([0]*n,[])

def prepare(components):
    n=sum(map(len,components))//2
    pos=[[] for _ in range(n)]
    edge=[];base=0
    for W in components:
        for i,x in enumerate(W):
            a=base+i; b=base+(i+1)%len(W)
            pos[x].append(a)
            edge.append((2*a+1,2*b))
        base+=len(W)
    assert all(len(L)==2 for L in pos)
    T=[];rows=[]
    for i,(l,r) in enumerate(pos):
        a,b,c,d=2*l,2*l+1,2*r,2*r+1
        T.append((((a,b),(c,d)),((a,d),(c,b)),((a,c),(b,d))))
        rows.append(sum(1<<j for j,(s,t)in enumerate(pos)if (l<s<r)!=(l<t<r)))
    def count(kinds):
        pr=list(range(4*n))
        def find(x):
            while pr[x]!=x:x=pr[x]
            return x
        def join(a,b):pr[find(a)]=find(b)
        for a,b in edge:join(a,b)
        for v,z in enumerate(kinds):
            for a,b in T[v][z]:join(a,b)
        return sum(i==x for i,x in enumerate(pr))
    return n,count,rows

def check(W):
    n,cnt,A=prepare(W)
    bestC=0;bestR=n;cases=0
    for ch in product(range(3),repeat=n):
        keep=sum(1<<i for i,x in enumerate(ch) if x)
        R=rank2([((A[i]^((ch[i]==2)<<i))&keep) for i in range(n) if ch[i]])
        nul=keep.bit_count()-R
        c=cnt(ch)
        assert c==len(W)+nul
        bestR=min(bestR,n-nul)
        bestC=max(bestC,c)
        cases+=1
    assert bestR==n-bestC+len(W)
    return cases,bestR,bestC

checks=0;num=0
for n in range(1,6):
    for W in words(n):
        k,_,_=check([W]);checks+=k;num+=1
r=random.Random(394)
extra=[]
for a,b in [(2,2),(2,3),(3,3),(1,5),(2,4)]:
    A=list(range(a))*2;B=list(range(a,a+b))*2;r.shuffle(A);r.shuffle(B)
    for W in ([A,B],[A+B]):
        k,R,C=check(W);checks+=k;extra.append((a,b,len(W),R,C))
# Independent degree-two padding check: each new label gets its own loop.
loops=0
for W in ((0,1,0,1), (0,1,2,0,1,2), (0,0,1,1,2,2)):
    _,R,C=check([W]);oldmax=max(W)+1
    for at in range(len(W)):
        # Insert a degree-two subdivision with a loop on an existing edge in the Euler walk.
        U=W[:at]+(oldmax,oldmax)+W[at:]
        _,R2,C2=check([U]);assert R2==R and C2==C+1;loops+=1
data=dict(status='PASS',exhaustive_canonical_double_words=num,transition_nullity_checks=checks,disconnected_and_matched_word_pairs=extra,loop_padding_fixtures=loops)
Path(__file__).with_name('result.json').write_text(json.dumps(data,indent=2)+'\n');print(json.dumps(data))

