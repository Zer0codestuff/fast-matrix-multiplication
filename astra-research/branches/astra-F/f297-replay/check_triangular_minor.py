from functools import cache
from itertools import product,combinations
from fractions import Fraction as F
import json

X=range(3)
a=(1,0,0);b=(0,1,0);d=(0,0,1);z=(0,0,0)
neg=lambda x:tuple(-u for u in x)
L=((z,a),(b,z),(neg(a),b),(d,z),(z,d))
R=((d,z,z,z,neg(a)),(z,d,z,neg(b),z),(z,z,d,a,neg(b)))
assert all(sum(R[i][k][u]*L[k][j][v]
                 +int(u!=v)*R[i][k][v]*L[k][j][u] for k in range(5))==0
           for i,j,u,v in product(range(3),range(2),X,X) if u<=v)

def pencil(v):
    a,b,c,d=v;f=lambda x:sum(u*t for u,t in zip(x,(a,b,d)))
    return [[c*int(i==j) for j in range(5)]+list(map(f,L[i])) for i in range(5)]+[
            list(map(f,R[i]))+[0,0] for i in range(3)]

def op(mat):
    return [list(u) for u in mat]
def target(tile,md=0):
    # Core target: [(a x+b y+d w), (c x+d y), c w].
    terms=((0,0,0),(1,1,0),(2,0,1),(3,1,1))
    terms+=(() if tile==0 else ((2,2,2),))
    terms+=(((3,2,0),) if tile==2 else ())
    W=3 if tile else 2
    mats=[[[0]*7 for _ in range(8)] for leg in range(4)]
    for t in range(4):
        mats[t]=pencil([int(i==t) for i in range(4)])
    big=[[0]*(7*W) for _ in range(8*W)]
    for t,x,y in terms:
        for i,j in product(range(8),range(7)):
            big[y*8+i][x*7+j]+=mats[t][i][j]
    return big

def match_det(a):
    rows=[tuple((j,v) for j,v in enumerate(row) if v) for row in a]
    @cache
    def f(i,bits):
        if i==len(rows):return (1,1)
        n=D=0
        for j,c in rows[i]:
            if bits>>j&1:continue
            cnt,e=f(i+1,bits|(1<<j))
            D+=c*e*(-1)**((bits>>(j+1)).bit_count())
            n+=cnt
        return n,D
    return f(0,0)

def rank(a,p):
    a=[[F(x) if p is None else x%p for x in row] for row in a]
    r=0
    for j in range(len(a[0])):
        i=next((k for k in range(r,len(a)) if a[k][j]),None)
        if i is None:continue
        a[i],a[r]=a[r],a[i]
        h=1/a[r][j] if p is None else pow(a[r][j],-1,p)
        for k in range(r+1,len(a)):
            c=a[k][j]*h
            if c:a[k]=[x-c*y if p is None else (x-c*y)%p for x,y in zip(a[k],a[r])]
        r+=1
    return r

cert={}
for p in (2,3,5,7):
    n=len(list(product(range(p),repeat=4)))
    hist={}
    for v in product(range(p),repeat=4):
        r=rank(pencil(v),p)
        assert r<=5 and (not v[2] or r==5)
        hist[r]=hist.get(r,0)+1
    K=target(2);K0=target(0);bare=target(1)
    assert rank(K,p)==21 and rank(K0,p)==14 and rank(bare,p)==19
    cert[p]={'sample_count':n,'rank_histogram':hist,'target_ranks':[21,14,19]}
n,f=match_det(target(2)[:21])
assert f==-1
plain=next((tuple(ii),g) for ii in combinations(range(16),14)
           if (g:=match_det([target(0)[i] for i in ii])[1]) in {-1,1})
assert rank(target(2),None)==21
print(json.dumps(dict(status='PASS',coupling_target_matching_count=n,coupling_minor=f,
                      core_minor_rows=list(plain[0]),core_minor=plain[1],
                      integer_identity_monomial_checks=36,small_characteristics=cert),indent=2))
