"""E03: exact reflection-equivariant 7-product kernel and sign/cost recursion."""
from fractions import Fraction as F
from itertools import product
import json
from random import Random


def kernel():
    U=((1,1),(-1,1),(0,-2))
    L=((F(1,2),F(-1,2),F(0)),(F(1,6),F(1,6),F(-1,3)))
    assert tuple(tuple(sum(L[i][a]*U[a][j] for a in range(3)) for j in range(2)) for i in range(2))==((1,0),(0,1))
    assert all(sum(x)==0 for x in L) and all(sum(x[j] for x in U)==0 for j in range(2))
    def coord(i,j):return tuple(U[i][x]*L[y][j] for x,y in product(range(2),repeat=2))
    def diff(i,j):return tuple(x-y for x,y in zip(coord(i,j),coord(i,i)))
    tr=(1,0,0,1)
    ts=[(tr,tr,tr)]+[(diff(i,j),diff(j,k),diff(k,i)) for i,j,k in product(range(3),repeat=3)
                     if len({i,j,k})==3]
    for i,j,k in product(range(4),repeat=3):
        x,y=divmod(i,2);z,w=divmod(j,2);r,s=divmod(k,2)
        assert sum(a[i]*b[j]*c[k] for a,b,c in ts)==int(y==z and w==r and s==x)
    trans=lambda a:tuple(x*q for x,q in zip(a,(1,-1,-1,1)))
    assert set(tuple(trans(x) for x in w) for w in ts)==set(ts)
    return ts


def tensor_eval(ts,A,B,C):
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    return sum(dot(a,A)*dot(b,B)*dot(c,C) for a,b,c in ts)


def block_eval(n,clusters,tests=4):
    ts=kernel();r=Random(n)
    blocks=[(i,i+1) for i in range(0,n-1,2)]+([(n-1,)] if n&1 else [])
    lab={}
    for q,blk in enumerate(clusters):
        for p in blk:lab[p]=q
    assert set(lab)==set(range(n//2))
    prod=0
    for _ in range(tests):
        A,B,C=[[[r.randint(-3,4) for j in range(n)] for i in range(n)] for role in range(3)]
        out=0;prod=0
        for i,j,k in product(range(len(blocks)),repeat=3):
            I,J,K=blocks[i],blocks[j],blocks[k]
            if i in lab and j in lab and k in lab and lab[i]==lab[j]==lab[k]:
                out+=tensor_eval(ts,tuple(A[x][y] for x in I for y in J),
                                 tuple(B[y][z] for y in J for z in K),
                                 tuple(C[z][x] for z in K for x in I));prod+=7
            else:
                for x,y,z in product(I,J,K):out+=A[x][y]*B[y][z]*C[z][x];prod+=1
        assert out==sum(A[x][y]*B[y][z]*C[z][x] for x,y,z in product(range(n),repeat=3))
    k=n//2-len(clusters)
    assert prod==n**3-sum(len(s)**3 for s in clusters)
    return dict(n=n,clusters=clusters,symmetry_codimension=k,products=prod,exact_dense_tests=tests)


def profile(maxn=32):
    R={1:[1]};how={1:['unit']}
    for n in range(2,maxn+1):
        m=n//2
        r=[];h=[]
        for c in range(n):
            q=min(c+1,m)
            opt=n**3-(q**3+m-q);key=['synchronized block clusters',q]
            for a in range(2,n):
                if n%a:continue
                b=n//a;need=c-(a-1)*(b-1)
                if need<0:continue
                for c1 in range(min(a-1,need)+1):
                    c2=min(b-1,need-c1)
                    x=R[a][c1]*R[b][c2]
                    if x<opt:opt=x;key=['tensor product',a,c1,b,c2]
            r.append(opt);h.append(key)
        R[n]=r;how[n]=h
    return {str(n):[dict(codim=c,upper=R[n][c],method=how[n][c])
                    for c in sorted({0, max(0,n//2-1), max(0,n-1-(n.bit_length()-1)),n-1})]
            for n in (2,4,8,12,16,24,32)}


def rectangle_profiles(formats=((7,7,9),(25,30,30),(13,14,14))):
    out=[]
    for m,n,p in formats:
        a,b,c=m//2,n//2,p//2
        for cost in sorted({2, min(a+b+c-1,4), min(a+b+c-1,8),a+b+c-1}):
            v,x,y,z=max((x*y*z,x,y,z) for x in range(1,a+1) for y in range(1,b+1)
                        for z in range(1,c+1) if x+y+z-1<=cost)
            out.append(dict(format=(m,n,p),symmetry_codimension_budget=cost,
                            selected_pair_block_counts=(x,y,z),saved_from_naive=v,products=m*n*p-v))
    return out


if __name__=='__main__':
    kernel()
    print(json.dumps({'kernel_exact_tensor_entries':64,
                      'blocks':[block_eval(5,[[0],[1]]),block_eval(6,[[0,1],[2]]),block_eval(8,[[0,1,2],[3]])],
                      'rank_vs_symmetry_profile':profile(),'rectangular_cluster_profiles':rectangle_profiles()},indent=2))
