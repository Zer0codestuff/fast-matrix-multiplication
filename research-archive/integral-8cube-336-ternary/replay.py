#!/usr/bin/env python3
"""Dependency-free independent archival replay for three integral 8-cube schedules."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import gzip
import json
root=Path(__file__).parent
def read(name,sha):
    q=(root/name).read_bytes()
    assert sha256(q).hexdigest()==sha
    return json.loads(gzip.decompress(q))
new=read('8x8x8-r336-ZT-rebased.json.gz',
         'd4c84e378be91941b439c4a2f03fb1c2e396326188dd8b309da57afb268c9e1a')
old=read('baseline-integral-336.json.gz',
         'b7c5e0a8932a22bbfd7af28637e5a6400165925066a584802ed5b8d67ab8825f')
tt=new['term_factors']
oo=old['term_factors']
assert old['original_full_source_sha256']==new['source_sha']
assert sha256((json.dumps(oo,separators=(',',':'))+'\n').encode()).hexdigest()==old['canonical_factors_sha256']
def mm(X,Y):
    return [[sum(a*b for a,b in zip(row,col))for col in zip(*Y)]for row in X]
def mat(x):return [x[j:j+8]for j in range(0,64,8)]
def flat(M):return sum(map(list,M),[])
I=[[int(i==j)for j in range(8)]for i in range(8)]
G,H=new['matrices'],new['inverses']
assert all(mm(g,h)==I and mm(h,g)==I for g,h in zip(G,H))
assert len(tt)==len(oo)==336
for u,v in zip(oo,tt):
    A,B,C=map(mat,u)
    J=[mm(mm(G[0],A),H[1]),mm(mm(G[1],B),H[2]),mm(mm(list(zip(*H[0])),C),list(zip(*G[2])))]
    assert list(map(flat,J))==v
def check(U,n,cap):
    assert len(U)==n
    N=64
    R=[0]*(N**3)
    for u in U:
        assert len(u)==3 and all(len(a)==64 and all(type(x) is int and abs(x)<=cap for x in a)for a in u)
        a,b,c=[[(i,x)for i,x in enumerate(v)if x]for v in u]
        assert a and b and c
        for i,p in a:
            for j,q in b:
                k0=N*(N*i+j)
                t=p*q
                for k,s in c:R[k0+k]+=t*s
    for i,j,k in product(range(8),repeat=3):
        R[4096*(8*i+j)+64*(8*j+k)+8*i+k]-=1
    assert not any(R)
    print(n, 'nonzero products, coefficient magnitude at most',cap,',',N**3,'exact ordered equations')
# Canonical Strassen, row-major with untransposed output.
U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
W=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
def expand(w,a,b,c):
    return [w[a][2*(i//4)+(j//4)]*w[b][2*(i//2%2)+(j//2%2)]*w[c][2*(i%2)+j%2]
            for i,j in product(range(8),repeat=2)]
ss=[[expand(w,a,b,c)for w in (U,V,W)]for a,b,c in product(range(7),repeat=3)]
check(oo,336,4)
check(tt,336,1)
check(ss,343,1)
print('All 64,512 termwise rebase coefficients and all three tensor identities passed.')
