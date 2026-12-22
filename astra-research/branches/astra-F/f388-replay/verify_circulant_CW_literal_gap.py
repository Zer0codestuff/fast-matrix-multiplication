from itertools import product,combinations
from pathlib import Path
import json

def rank2(rows):
    D={}
    for x in rows:
        while x and x.bit_length() in D:x^=D[x.bit_length()]
        if x:D[x.bit_length()]=x
    return len(D)
def matrices(n,w,small=False):
    S=[(0,)]+([(0,1,3)] if small else [(0,n+i,4*n+2*i) for i in range(1,n)])
    diffs=[(a-b)%w for t in S for a in t for b in t if a!=b]
    assert len(diffs)==len(set(diffs))
    A=[[sum(1<<((x+s)%w)for s in row) for x in range(w)] for row in S]
    assert all(rank2(t)==w for t in A)
    return A
def atom(ring,x,y):
    C={}
    for i,a in x.items():
        for j,b in y.items():C[i+j]=(C.get(i+j,0)+a*b)%ring
    return {i:a for i,a in C.items() if a}
def tape(p,small=True):
    n,w=2,8; A=matrices(n,w,True);types=[0,1,0,1];delete=set() if p==2 else {(1,j) for j in range(1,w+1)}
    G={};S={}
    for i,j in combinations(range(4),2):
        for a,b in product(range(1,w+1),repeat=2):
            c=((A[types[i]][a-1]&A[types[j]][b-1]).bit_count()%2)
            x,y=(i,a),(j,b);G[x,y]=c
            if x in delete:S[x,y]=c
            elif y in delete:S[y,x]=c
    T=[]
    for k in range(w):
        L=[]
        for i,j in enumerate(types):
            L.append({0:{0:1},**{a:{1:int(A[j][a-1]>>k&1)} for a in range(1,w+1) if (i,a) not in delete}})
        T.append(({-2:1},L))
    T.append(({-3:-1},[{0:{0:1},**{a:{2:A[j][a-1].bit_count()} for a in range(1,w+1) if (i,a) not in delete}} for i,j in enumerate(types)]))
    T.append(({-3:1,-2:-w},[{0:{0:1},w+1:{3:1},**{a:{2:-1,3:-w}for j,a in delete if j==i}}for i in range(4)]))
    for i,a in delete:
        T.append(({-1:1},[{a:{0:1}} if j==i else {0:{0:1},**{b:{1:S.get(((i,a),(j,b)),0)}for b in range(1,w+1)}}for j in range(4)]))
    assert len(T)==(w+2 if p==2 else n*w+2)
    counter=0
    for tup in product(range(w+2),repeat=4):
        nz=[(i,a) for i,a in enumerate(tup) if a]
        want=0
        if len(nz)==1 and nz[0][1]==w+1:want=1
        if len(nz)==2:want=G.get(tuple(nz),0)
        got={}
        for wr,L in T:
            x=wr
            for z,leg in zip(tup,L):
                x=atom(p,x,leg.get(z,{}))
                if not x:break
            for i,a in x.items():got[i]=(got.get(i,0)+a)%p
        assert got.get(0,0)==want and not any(i<0 and a for i,a in got.items())
        counter+=1
    return counter
tasks=[(n,2**((12*n-1).bit_length())) for n in range(2,14)]+[(2,128),(3,128),(4,128)]
checks=0
for n,w in tasks:
    A=matrices(n,w)
    for i,j in product(range(n),repeat=2):
        for a,b in product(range(w),repeat=2):
            v=(A[i][a]&A[j][b]).bit_count()
            assert (v%2)-v==(-2 if i==j and i>0 and a==b else 0)
            checks+=1
r=dict(status='PASS',circulant_fixtures=len(tasks),all_integer_carry_block_coefficients=checks,complete_four_mode_fixture_coefficients={p:tape(p) for p in (2,3,5)})
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))

