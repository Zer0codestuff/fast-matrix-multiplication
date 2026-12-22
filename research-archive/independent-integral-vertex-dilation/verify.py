#!/usr/bin/env python3
"""Portable exact replay (standard-library Python; adapted from an independent replay)."""
from pathlib import Path
from itertools import product
import json,hashlib
P=Path(__file__).resolve().parent
D=P
pp=D/'vertex-tape-48.json'
pg=D/'factors-8x12x12-720.json'
sha='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
shb='43cc600e36ef305dfede5d8daa7f83b1210f3ef8663d180ced8039da79afd7eb'
assert hashlib.sha256(pp.read_bytes()).hexdigest()==sha and hashlib.sha256(pg.read_bytes()).hexdigest()==shb
Z=json.loads(pp.read_text())['slot_factors'];R=json.loads(pg.read_text());assert len(Z)==48
def prod(T):
    p=1
    for t in T:p*=t
    return p
E=[[0]*6 for _ in range(3)]
degper=[];costper=[];nz=0
for S in Z:
    K=[];H=[]
    for a,L in enumerate(S):
        assert len(L)==16 and any(c for d,c in L)
        for e,c in L:
            assert len(e)==6 and all(type(x)==int and x>=0 for x in e)
            assert all(x==0 for k,x in enumerate(e) if k//2!=a)
            assert all(len(u)==3 and all(type(x)==int and x>=0 for x in u)
                       and type(v)==int and v!=0 and u[(a+2)%3]==0 for u,v in c)
            assert len(set(tuple(u) for u,v in c))==len(c)
            E[a]=[max(x,y) for x,y in zip(E[a],e)]
            nz+=bool(c)
        K.append(sum(bool(c)for e,c in L))
    assert all(K)
for S in Z:
    deg=[]
    bound=[]
    for a,L in enumerate(S):
        deg.append([max(u[j]+E[a][2*j]+E[a][2*j+1]-e[2*j]-e[2*j+1]for e,c in L for u,v in c)for j in range(3)])
        bound.append(max(sum(abs(v)for u,v in c)*2**sum(E[a][i]-e[i]for i in (1,3,5))for e,c in L))
    degper.append([sum(x)for x in zip(*deg)]);costper.append(prod(bound))
EC=[sum(x)for x in zip(*E)]
B0=sum(costper)+2**sum(EC[i]for i in (1,3,5))
G=[max(max(u[j]for u in degper),sum(EC[2*j:2*j+2]))for j in range(3)]
packing=B0+2
T=[packing,packing**(G[0]+1),packing**((G[0]+1)*(G[1]+1))]
V=[x for t in T for x in (t,t-1)]
H0=prod(z**m for z,m in zip(V,EC))
H={}
for S in Z:
    L=[]
    for a,Rr in enumerate(S):
        F=[]
        for i,(e,c)in enumerate(Rr):
            if c:F.append((i,sum(v*prod(z**k for z,k in zip(T,u))for u,v in c)*prod(z**(mm-dd)for z,mm,dd in zip(V,E[a],e))))
        L.append(F)
    for (i,u),(j,v),(k,w) in product(*L):H[i,j,k]=H.get((i,j,k),0)+u*v*w
for i,j,k in product(range(16),repeat=3):
    i0,j0=divmod(i,4);j1,k0=divmod(j,4);k1,i1=divmod(k,4)
    assert H.get((i,j,k),0)==H0*int(i0==i1 and j0==j1 and k0==k1)


sizes=(2,3,3)
D0=R['inner_recipe'];Ts=R['companions'];MM=R['term_factors']
assert R['source_sha']==sha
assert hashlib.sha256(json.dumps(D0).encode()).hexdigest()==R['inner_recipe_sha256']
def shape(A):
    return tuple(map(len,[A,A[0]]))
def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def transpose(A):
    return list(map(list,zip(*A)))
def mul(A,B):
    return [[sum(u*v for u,v in zip(row,col)) for col in zip(*B)] for row in A]
from itertools import permutations
def det(M):
    q=len(M)
    return sum(((-1)**sum(s[i]>s[j] for i in range(q)for j in range(i+1,q)))*prod(M[i][s[i]]for i in range(q))for s in permutations(range(q)))
def adjinv(M):
    d=det(M);assert abs(d)==1
    n=len(M)
    C=transpose([[(-1)**(a+b)*det([[z for j,z in enumerate(row)if j!=b]for i,row in enumerate(M)if i!=a])*d for b in range(n)]for a in range(n)])
    assert mul(C,M)==mul(M,C)==eye(n)
    return C
Ti=[(adjinv(M),adjinv([[x-int(i==j)for j,x in enumerate(row)]for i,row in enumerate(M)]))for M in Ts]
Pows={}
def mat(j,u,v,w):
    key=(j,u,v,w)
    if key not in Pows:
        R=eye(sizes[j])
        for h,T in zip((u,v,w),(Ts[j],*Ti[j])):
            for _ in range(h):R=mul(R,T)
        Pows[key]=R
    return Pows[key]
dim=(8,12,12)
assert tuple(shape(A)for A in MM)==((720,96),(720,144),(720,96))
assert all(type(x)==int for A in MM for row in A for x in row)
for h,S in enumerate(Z):
    for a,L in enumerate(S):
        b=(a+1)%3
        s,t=(a,b) if a<2 else (b,a)
        ss,tt=sizes[s],sizes[t]
        Q=[[0]*(16*ss*tt)for _ in range(15)]
        for j,(e,c)in enumerate(L):
            u,v=divmod(j,4);x,y=(u,v)if a<2 else (v,u)
            for k,q in c:
                X=mat(s,k[s],e[2*s],e[2*s+1]);Y=mat(t,k[t],e[2*t],e[2*t+1])
                if a<2:X,Y=transpose(X),transpose(Y)
                for i,M in enumerate(D0[a]):
                    D=mul(mul(X,M),Y)
                    for u0,v0 in product(range(ss),range(tt)):
                        index=4*tt*(x*ss+u0)+y*tt+v0
                        Q[i][index]+=q*D[u0][v0]
        assert Q==MM[a][15*h:15*h+15]
def sparse_brent(M,abc):
    D={}
    for S in zip(*M):
        T=[[(i,v)for i,v in enumerate(R)if v]for R in S]
        assert all(T)
        for (i,u),(j,v),(k,w) in product(*T):D[i,j,k]=D.get((i,j,k),0)+u*v*w
    n,m,k=abc
    for a,b,c in product(range(n*m),range(m*k),range(n*k)):
        i,j=divmod(a,m);j1,l=divmod(b,k);i1,l1=divmod(c,k)
        assert D.get((a,b,c),0)==int(i==i1 and j==j1 and l==l1)
    return n*m*m*k*n*k
hs=sparse_brent([[sum(v,[])for v in A]for A in D0],sizes)
big=sparse_brent(MM,dim)
assert big==1327104
active2=sum(all(any(x%2 for x in v)for v in t)for t in zip(*MM));assert active2==720
print(json.dumps({'status':'PASS','independent_vertex_coefficients':4096,
                  'ordered_factor_vectors':2160,'inner_coefficients':hs,
                  'integer_flat_coefficients':big,'products_active_mod2':active2},indent=2))
