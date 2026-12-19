"""Finite models for five polar cubes after the lifting-integrality step."""
import argparse,json
from itertools import product,combinations
from itertools import combinations_with_replacement
from functools import reduce
from operator import xor
from pathlib import Path
from fmm_binary_cyclic_diagonal_template import bits,rankrows
from fmm_dyadic_four_local_cube_algebras import algebra,closure

def alg5(kind,c):
    B=[[0]*5 for _ in range(5)]
    for i in range(5):B[0][i]=B[i][0]=1<<i
    def push(i,j,v):
        B[i][j]=B[j][i]=v
    if kind=='curvilinear':
        for i,j in product(range(1,5),repeat=2):B[i][j]=1<<(i+j) if i+j<5 else 0
    if kind=='emb3':
        for k,(i,j) in enumerate(combinations_with_replacement(range(1,4),2)):
            push(i,j,(c>>k&1)*16)
    if kind in ('emb2_square','emb2_long'):
        for k,(i,j) in enumerate(((1,1),(1,2),(2,2))):
            push(i,j,(c>>(2*k)&3)<<3)
        if kind=='emb2_long':
            push(1,3,(c>>6&1)*16)
            push(2,3,(c>>7&1)*16)
    def mul(a,b):return reduce(xor,(B[i][j] for i,j in product(bits(a),bits(b))),0)
    return mul,B

def mul_selector(desc):
    if desc[0]=='local':
        _,n,k,c=desc
        return alg5(k,c)[0] if n==5 else algebra(n,k,c),1
    _,k,c=desc
    v=1 if desc[0]=='prod13' else 2
    M=algebra(v,'curvilinear',0);N=algebra(2 if desc[0]=='prod22' else 3,k,c)
    mask=(1<<v)-1
    return lambda a,b:M(a&mask,b&mask)^(N(a>>v,b>>v)<<v),1|(1<<v)

def algebras():
    yield ('local',4,'curvilinear',0)
    yield ('local',4,'squarezero',0)
    for k in range(1,8):yield ('local',4,'embedded2',k)
    yield ('prod13','squarezero',0);yield ('prod13','curvilinear',0);yield ('prod22','curvilinear',0);yield ('prod23','squarezero',0);yield ('prod23','curvilinear',0)
    yield ('local',5,'squarezero',0);yield ('local',5,'curvilinear',0)
    for k in range(1,64):yield ('local',5,'emb3',k)
    for desc,K in (('emb2_square',64),('emb2_long',256)):
        for k in range(K):
            M,B=alg5(desc,k)
            if rankrows(B[i][j] for i,j in product(range(1,5),repeat=2))!=2:continue
            R=rankrows(M(B[i][j],1<<l) for i,j,l in product(range(1,5),repeat=3))
            if R!=(desc=='emb2_long'):continue
            if any(M(M(1<<i,1<<j),1<<l)!=M(1<<i,M(1<<j,1<<l)) for i,j,l in product(range(1,5),repeat=3)):continue
            yield ('local',5,desc,k)

def vals(d,U):
    return [reduce(xor,(U[i] for i in bits(u)),0) for u in range(1<<d)]

def run(desc):
    m0,u=mul_selector(desc);n=desc[1] if desc[0]=='local' else (4 if desc[0] in ('prod13','prod22') else 5)
    tab=[[m0(a,b) for b in range(1<<n)] for a in range(1<<n)]
    def m(a,b):return tab[a][b]
    basis=[1<<i for i in range(n)]
    E=[basis]
    if n==5:
        for i in range(1,32):
            if (i&u).bit_count()%2:continue
            p=(i&(-i)).bit_length()-1
            L=[1<<j if not(i>>j&1) else ((1<<j)|(1<<p)) for j in range(5) if j!=p]
            assert u in vals(len(L),L)
            if len(closure(L,m))==32:E.append(L)
    o=[]
    for X in E:
        N=len(X);V=vals(N,X)
        tcache={}
        for ell,f in product(V,range(1,1<<n)):
            val=lambda z:(f&z).bit_count()%2
            if any(val(m(ell,m(y,y)^m(ell,y))) for y in X):continue
            rr=rankrows(sum(val(m(ell,m(a,b)))<<i for i,b in enumerate(X)) for a in X)
            if rr<4:continue
            if f not in tcache:
                tcache[f]=sum(val(m(m(x,y),z))<<(N*N*i+N*j+l)
                  for (i,x),(j,y),(l,z) in product(enumerate(X),repeat=3))
            T=tcache[f]
            o.append(dict(desc=desc,basis=X,ell=ell,lambda_mask=f,central_rank=rr,tensor=T))
    return o

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    o=[];D=list(algebras())
    for z in D:o.extend(run(z))
    Path(a.out).write_text(json.dumps(dict(algebras=len(D),models=o),indent=2))
    print(len(D),'algebras,',len(o),'central models')
