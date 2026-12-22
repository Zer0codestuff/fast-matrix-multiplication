from itertools import product
from pathlib import Path
import json

def at(p,j,shift):
    z=[0]*shift
    while j:z.append(j%p);j//=p
    return z
def sub(a,b,p):
    return [((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b)))]
def v(a):return next((i for i,x in enumerate(a) if x),None)
def E(p,a,k):
    total=a*k
    while a:a//=p;total+=a
    return total

def rank(A,p):
    A=[list(row) for row in A];n=len(A);r=0
    for j in range(len(A[0])):
        z=next((i for i in range(r,n) if A[i][j]%p),None)
        if z is None:continue
        A[z],A[r]=A[r],A[z]
        u=pow(A[r][j],-1,p)
        A[r]=[a*u%p for a in A[r]]
        for k in range(r+1,n):
            u=A[k][j]
            A[k]=[(a-u*b)%p for a,b in zip(A[k],A[r])]
        r+=1
        if r==n:break
    return r
def syzygy_fixture(p,m,d):
    B=[a for a in product(range(d+2),repeat=m) if sum(a)==d+1]
    inds={a:i for i,a in enumerate(B)}
    count=0
    for u in product(range(p),repeat=m):
        if not any(u):continue
        cols=[]
        for a in B:
            for i in range(m):
                if not a[i]:continue
                for j in range(m):
                    if i==j:continue
                    beta=tuple(x-(k==i)+(k==j) for k,x in enumerate(a))
                    c=[0]*len(B);c[inds[a]]=u[j];c[inds[beta]]=-u[i]
                    cols.append(c)
        assert rank(list(zip(*cols)),p)==len(B)-1
        count+=1
    return count

def tape_fixtures(p,groups,k):
    S=[]
    for m,d in groups:
        S.append([a for a in product(range(d+1),repeat=m) if sum(a)<=d])
    L=[sum(G,()) for G in product(*S)]
    lim=sum(E(p,d,k) for m,d in groups)
    assert max(sum(E(p,a,k) for a in alpha) for alpha in L)==lim
    checks=0
    for alpha in L:
        for beta in L:
            if any(a<b for a,b in zip(alpha,beta)):continue
            val=0
            for a,b in zip(alpha,beta):
                for i in range(a+1):
                    if b!=i:val+=v(sub(at(p,b,k),at(p,i,k),p))
            assert val<=lim
            checks+=1
    return checks

syzygy=0;tape=0
for p in (2,3,5,7):
    for m,d in ((2,1),(2,2),(2,3),(2,6),(3,2),(4,1)):
        syzygy+=syzygy_fixture(p,m,d)
    for k in (1,2,3,10):
        for groups in (((2,3),),((3,1),(2,2)),((2,2),(2,3)),((3,1),(2,1),(2,1))):
            tape+=tape_fixtures(p,groups,k)
r=dict(status='PASS',residue_syzygy_directions=syzygy,grouped_denominator_valuations=tape)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
