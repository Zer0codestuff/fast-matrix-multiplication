#!/usr/bin/env python3
"""Exact replay of common-flag cycle bounds; no external dependencies."""
from itertools import permutations, product
from random import Random
import json
from transvection_test import F
from common_all_fields_test import double_kernel


def sign(p):
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])


def function(p,k,high,at):
    h=k//2
    lo=list(range(h)); hi=list(range(h+1,2*h+1)); y=h; z=2*h+1
    cols=lo+([y] if k%2 and not high else [])
    rows=hi+([z] if k%2 and high else [])
    s=0
    for a,b in product(permutations(range(len(rows))),permutations(range(len(cols)))):
        indices=[]
        for j in range(h):
            indices += [(lo[j],hi[j]),(rows[a[j]],cols[b[j]])]
        if k%2:
            indices += [(rows[a[-1]],z) if high else (y,cols[b[-1]])]
        s+=sign(a)*sign(b)*at(indices)
    return s%p


def target(indices):
    return int(all(v==indices[(j+1)%len(indices)][0] for j,(u,v) in enumerate(indices)))


def parity_and_scalar(p,k):
    rng=Random(1700+k*p)
    d=2*(k//2+1)
    actual=function(p,k,False,target)
    assert actual in (1,p-1)
    if k%2:
        assert function(p,k,True,target)==0
    fixtures=0
    for mode in ('scalar','residual','deficient') if k%2 else ('deficient',):
        for _ in range(7):
            M=[[[rng.randrange(p) for j in range(d)] for i in range(d)] for l in range(k)]
            h=k//2
            if mode=='scalar':
                M[-1]=[[int(i==j) for j in range(d)] for i in range(d)]
            if mode in ('residual','deficient'):
                for r in range(h):
                    for i in range(h+1,d):
                        M[2*r+1][i][h]=0
                        M[2*r+1][-1][i-(h+1)]=0
                    M[2*r+1][-1][h]=0
                    if mode=='deficient':
                        for i in range(h+1,d):M[2*r+1][i][h-1]=0
                if mode=='residual':
                    for i in range(h+1):
                        M[-1][i][h]=0
                        M[-1][-1][i+h+1]=0
            def at(indices):
                z=1
                for l,(i,j) in enumerate(indices):z=z*M[l][i][j]%p
                return z
            a=function(p,k,False,at)
            b=function(p,k,True,at) if k%2 else 0
            if mode=='scalar':assert a==b
            else:assert a==b==0
            fixtures+=1
    return dict(p=p,k=k,target_value=actual,fixtures=fixtures)


def range_kernel(p,A,D=None):
    """Return rank and an explicit kernel of a row-list matrix over F_p."""
    A=[list(a) for a in A]
    D=len(A[0]) if D is None else D
    piv=[]; lo=0
    for j in range(D):
        i=next((i for i in range(lo,len(A)) if A[i][j]%p),None)
        if i is None:continue
        A[i],A[lo]=A[lo],A[i]
        inv=pow(A[lo][j]%p,-1,p)
        A[lo]=[a*inv%p for a in A[lo]]
        for i in range(len(A)):
            if i==lo or A[i][j]%p==0:continue
            v=A[i][j]%p
            A[i]=[(a-v*b)%p for a,b in zip(A[i],A[lo])]
        piv.append(j);lo+=1
    K=[]
    for i in set(range(D))-set(piv):
        x=[0]*D;x[i]=1
        for k,j in enumerate(piv):x[j]=(-A[k][i])%p
        K.append(x)
    return lo,K


def shear(p,h,N,mode):
    rng=Random(4055+h+N*p)
    d=h+1;n=2*d+N; H=d+N
    terms=[]
    for k in range(2*h+1):
        A=[[0]*n for _ in range(n)]
        for t in range(h):A[H+t][t]=1
        for i,j in product(range(d),repeat=2):A[i][H+j]=rng.randrange(p)
        for i,j in product(range(h),repeat=2):
            A[i][j]=rng.randrange(p); A[H+i][H+j]=rng.randrange(p)
        mu=rng.randrange(p)
        A[h][h]=mu
        A[-1][-1]=(mu+(mode=='different'))%p
        for i in range(d,H):A[i][i]=mu
        if mode=='more-crossing':A[-1][h]=1
        terms.append(A)
    X=list(product(range(d),range(d,H)));Y=list(product(range(d,H),range(H,n)));Z=list(product(range(d),range(H,n)))
    def comm(entry,A):
        u,v=entry
        return [((A[v][j] if i==u else 0)-(A[i][u] if j==v else 0))%p for i,j in product(range(n),repeat=2)]
    cols=[sum((comm(w,A) for A in terms),[]) for w in X+Y+Z]
    rank_all,_=range_kernel(p,zip(*cols))
    rank_xy,K=range_kernel(p,zip(*cols[:len(X)+len(Y)]))
    assert rank_xy<=rank_all<=rank_xy+d*d
    assert len(K)==(2*N if mode=='same' else N if mode=='different' else 0)
    assert rank_xy==2*d*N-len(K)
    for v in K:
        for i,j in X:
            if i!=h:assert v[X.index((i,j))]==0
        for i,j in Y:
            if j!=n-1:assert v[len(X)+Y.index((i,j))]==0
    return dict(p=p,h=h,N=N,mode=mode,restricted_kernel=len(K),full_orbit_exponent=rank_all)


def identity(b):return [[int(i==j) for j in range(b)] for i in range(b)]
def unit_update(b,i,j):
    A=identity(b);A[i][j]=(A[i][j]+1)%3
    return A


def basis(b):
    if b==2:return [identity(2),[[1,0],[0,2]],[[0,1],[1,0]],[[0,1],[2,0]]]
    B=[identity(b)]+[unit_update(b,i,j) for i,j in product(range(b),repeat=2) if i!=j and (i,j)!=(0,1)]
    B+=[unit_update(b,i,i) for i in range(1,b)]
    C=unit_update(b,0,0); C[0][1]=C[1][2]=1
    return B+[C]


def filler(b):
    B=basis(b)
    flatten=lambda A:tuple(v%3 for r in A for v in r)
    def scale(a,A):return tuple(a*x%3 for x in A)
    def primitive(A):return scale(pow(next(a for a in A if a),-1,3),A)
    B0=[flatten(A) for A in B]
    assert len(B)==b*b and range_kernel(3,B0)[0]==b*b
    pairs={}
    for j,A in enumerate(B):
        assert range_kernel(3,A)[0]==b
        C=[flatten([[(x+t*y)%3 for x,y in zip(A[0],A[1])]]+A[1:]) for t in range(3)]
        assert len(set(map(primitive,C)))==3
        assert min(map(primitive,C)) not in pairs
        pairs[min(map(primitive,C))]=C
        assert not any(sum(x)%3 for x in zip(*C))
        for c in range(3):
            a=next(a for a in (1,2) if (a+c)%3)
            assert all((a+(c if i==0 else 0))%3 for i in range(3))
            assert tuple(sum(((a+(c if i==0 else 0))*R[k]) for i,R in enumerate(C))%3
                         for k in range(b*b))==scale(c,B0[j])
    return dict(b=b,basis_lines=len(B),distinct_shear_fibers=len(pairs))


if __name__=='__main__':
    print(json.dumps(dict(
        alternating_and_paired_charts=[parity_and_scalar(p,k) for p in (2,3,5) for k in range(2,10)],
        shear_equations=[shear(p,h,N,mode) for p in (2,3,5) for h,N in ((1,1),(1,3),(2,2),(3,1))
                         for mode in ('same','different','more-crossing')],
        binary_and_odd_kernel_checks=[double_kernel(F(p),n) for p,n in ((2,4),(3,4),(5,4))],
        native_f3_basis_checks=[filler(b) for b in range(2,12)]),indent=2))
