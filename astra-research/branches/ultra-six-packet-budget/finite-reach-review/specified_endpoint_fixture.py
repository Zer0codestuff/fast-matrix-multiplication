#!/usr/bin/env python3
"""Direct ordinary exact endpoint checks and strict ternary path replay."""
from itertools import product
import json
from small_alphabet_stencils import repeat,signed_rows


def eye(d):return [[int(i==j)for j in range(d)]for i in range(d)]
def mul(A,B):return [[sum(x*y for x,y in zip(a,b))for b in zip(*B)]for a in A]
def inverse(M):
    n=len(M);I=eye(n);L=[[x-y for x,y in zip(a,b)]for a,b in zip(M,I)];LL=mul(L,L);assert not any(map(any,mul(LL,L)))
    R=[[a-b+c for a,b,c in zip(x,y,z)]for x,y,z in zip(I,L,LL)]
    assert mul(M,R)==I and max(abs(x)for t in M+R for x in t)<=1
    return tuple(zip(*R))


def basis(M):return [(tuple(b),tuple(c))for b,c in zip(M,inverse(M))]

def target(V):
    d=2;m=len(V);h=3*m;N=d+1+m*h;B=eye(N)
    t=V[-1]
    for i in range(d):B[d][i]=(t>>i)&1
    for k,v in enumerate(V):
        for j in range(h):
            idx=d+1+k*h+j;B[idx][d]=1
            for i in range(d):B[idx][i]=(v>>i)&1
    return B


def ordinary_ballast(N):
    n=2;nb=4
    while 3*nb*(1+(n**3+N-1).bit_length())>n*n-N:n+=1
    d=n*n;T=[];anchors=[(1,1<<(i*n+j),1<<(j*n+k),1<<(k*n+i))for i,j,k in product(range(n),repeat=3)]
    anchors+= [(-1,1,1<<i,1<<i)for i in range(N)]
    for g,(w,a,b,c) in enumerate(anchors):
        for x in range(1,1<<nb):
            u=x;y=g;j=0
            while y:
                if y&1:u|=x<<(nb*(j+1))
                j+=1;y>>=1
            F=repeat(u,3);T.append((w*(-1)**(x.bit_count()+1),a|F,b|(F<<(N-1)),c|(F<<(N-1))))
    for i,C in enumerate((1,N,N),1):
        S={v[i]>>C for v in T};assert 0 not in S and len(T)==len(S)
    rows,b=signed_rows(d,T);want=[0]*(d*d)
    for i,j,k in product(range(n),repeat=3):want[(i*n+j)*d+j*n+k]=1<<(b*(k*n+i))
    return n,T,rows,b,want


def check_endpoint(n,rows,b,M,want):
    P=basis(M);r=list(rows)
    for u,v in P:
        x=sum(q<<(b*i)for i,q in enumerate(v))
        for j,q in enumerate(u):r[j]+=q*x
    assert r==want


def path(V):
    d=2;m=len(V);h=3*m;N=d+1+m*h;A=eye(N);out=target(V);moves=0;coef=0
    def sh(i,j,s):
        nonlocal moves,coef
        old=basis(A)
        A[i]=[x+s*y for x,y in zip(A[i],A[j])]
        new=basis(A)
        assert all(old[k]==new[k]for k in range(N)if k not in(i,j))
        for u,v in product(range(N),repeat=2):assert sum(old[k][0][u]*old[k][1][v]for k in(i,j))==sum(new[k][0][u]*new[k][1][v]for k in(i,j));coef+=1
        moves+=1
    cur=V[0];assert cur==0
    for k,v in enumerate(V):
        if k:
            u=cur^v;assert u.bit_count()==1;i=u.bit_length()-1
            sh(d,i,1 if v>>i&1 else -1);cur=v
        for j in range(h):sh(d+1+k*h+j,d,1)
    assert A==out and moves==m*h+m-1
    return moves,coef


def run():
    Y=target((0,1));Q=target((0,3));N=len(Y);assert N==len(Q)==15
    n,T,rows,b,E=ordinary_ballast(N);I=eye(N)
    for M in (I,Y,Q):check_endpoint(n,rows,b,M,E)
    mv,c=path((0,1));assert ((0^3).bit_count())==2
    return dict(order=n,core_dimension=N,counts=[len(T)+N]*3,ordered_brent_each=n**6,zero_brent_each=n**6-n**3,exact_binary_endpoints_by_reduction=3,ordered_local_coefficients=c,allowed_moves=mv,positive='0->1',negative='0->3',endpoints='unordered physical list',max_integer_factor=1)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
