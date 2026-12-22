from itertools import product
from pathlib import Path
import json

def gf2par(x):return x.bit_count()&1
def quad(x):return ((x&1)*((x>>1)&1))^(((x>>2)&1)*((x>>3)&1))
def rank(A,p):
    A=[list(a)for a in A]
    if not A:return 0
    j=0
    for i in range(len(A[0])):
        at=next((k for k in range(j,len(A))if A[k][i]%p),None)
        if at is None:continue
        A[j],A[at]=A[at],A[j]
        m=pow(A[j][i],-1,p)
        A[j]=[z*m%p for z in A[j]]
        for k in range(j+1,len(A)):
            c=A[k][i]
            A[k]=[(x-c*y)%p for x,y in zip(A[k],A[j])]
        j+=1
        if j==len(A):break
    return j
counts=0;fixtures=[]
for k in range(4,9):
    groups=[[x for x in range(1,1<<k) if quad(x)==a]for a in (0,1)]
    minima=[min(sum(gf2par(a&x)for x in G)for a in range(1,1<<k))for G in groups]
    assert min(minima)>=2
    M=[[gf2par(a&b)for b in groups[1]]for a in groups[0]]
    assert rank(M,2)==k
    counts+=2*((1<<k)-1)
    fixtures.append(dict(k=k,parts=[len(g)for g in groups],minimum_word_weights=minima,cross_rank=k))
complete=0
for a,b,i,j in product(range(4,10),range(4,10),range(2,8),range(2,8)):
    if i>a-2 or j>b-2:continue
    M=[[int((u<i)==(v>=j))for v in range(b)]for u in range(a)]
    assert rank(M,2)==rank(M,3)==2
    # In the actual layout each side receives >=2 copies of each block.
    exclusive=[{u for u in range(a)if col[u]} for col in zip(*M)]
    assert all(len(s)>=2 for s in exclusive)
    complete+=1
r=dict(status='PASS',parity_hyperplane_checks=counts,parity_fixtures=fixtures,complete_bipartite_cut_fixtures=complete)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
