"""Finite exact checks of weighted skew, complements, and lane tests (not an MM-rank search)."""
import random
from fractions import Fraction

def rank(rows,p):
    A=[list(map(lambda x:x%p,r)) for r in rows]
    if not A: return 0
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[k]=A[k],A[i]
        u=pow(A[k][j],-1,p)
        A[k]=[u*x%p for x in A[k]]
        for i in range(k+1,len(A)):
            u=A[i][j]
            if u:A[i]=[(x-u*y)%p for x,y in zip(A[i],A[k])]
        k+=1
    return k

def matcols(A):
    return [list(z) for z in zip(*A)]

def skew(L,p):
    d=len(L); z=len(L[0]); n=len(L[0][0])
    cols=[]
    for i in range(d):
        for j in range(i+1,d):
            for v in range(n):
                b=[0]*(d*z)
                b[i*z:(i+1)*z]=[L[j][k][v] for k in range(z)]
                b[j*z:(j+1)*z]=[-L[i][k][v] for k in range(z)]
                cols.append(b)
    prefix=[0]+[rank([c for A in L[:j] for c in matcols(A)],p) for j in range(1,d+1)]
    eq1=sum((d-j)*(prefix[j]-prefix[j-1]) for j in range(1,d+1))
    eq2=sum(prefix[1:d])
    assert eq1==eq2
    exact=rank(cols,p)
    assert exact>=eq1,(p,d,z,n,exact,eq1)
    return exact==eq1

def dot(a,b,p):return sum(x*y for x,y in zip(a,b))%p

def lane_scalar(w,p,rng):
    while rank(B:=[[rng.randrange(p) for i in range(w)] for j in range(w)],p)!=w:
        pass
    coeff=[rng.randrange(1,p) for j in range(w)]
    b=[sum(coeff[j]*B[j][i] for j in range(w))%p for i in range(w)]
    mats=[]
    for a in B+[b]:
        i=next(i for i in range(w) if a[i])
        for j in range(w):
            if j==i:continue
            u=[0]*w;u[i]= -a[j]*pow(a[i],-1,p)%p; u[j]=1
            assert dot(a,u,p)==0
            mats.append([a[x]*u[y] for x in range(w) for y in range(w)])
    assert rank(mats,p)==w*w-1
    assert all(sum(a[i*w+i] for i in range(w))%p==0 for a in mats)

def slot(k,z,restrict,p,rng):
    blocks=[]
    for _ in range(k):
        n=rng.randrange(2,7)
        block=[]
        for j in range(n-1):
            block.append([rng.randrange(p) for i in range(z)])
        block.append([sum(x[i] for x in block)%p for i in range(z)])
        blocks.append(block)
    piv=[];ids=set()
    pairs=[(i,j) for i,b in enumerate(blocks) for j in range(len(b))]
    rng.shuffle(pairs)
    for i,j in pairs:
        a=blocks[i][j][restrict:]
        if rank(piv+[a],p)>len(piv):
            piv.append(a); ids.add((i,j))
    survivors=[(i,[a for j,a in enumerate(b) if (i,j) not in ids]) for i,b in enumerate(blocks)]
    assert all(b for i,b in survivors)
    assert sum(max(2-len(b),0) for i,b in survivors)<=len(piv)

if __name__=='__main__':
    rng=random.Random(955)
    for p in (2,3,7,11):
        eq=0
        for _ in range(1000):
            d,n,z=rng.randrange(2,10),rng.randrange(1,8),rng.randrange(1,14)
            if rng.randrange(3)==0:
                # A jointly low-image family, stressing successive saturation.
                a=rng.randrange(1,z+1)
                L=[[[rng.randrange(p) if k<a else 0 for j in range(n)] for k in range(z)] for _ in range(d)]
            else:
                L=[[[rng.randrange(p) for j in range(n)] for k in range(z)] for _ in range(d)]
            eq+=skew(L,p)
        for w in range(2,9):
            for _ in range(25): lane_scalar(w,p,rng)
        for _ in range(100): slot(rng.randrange(3,10),11,rng.randrange(0,11),p,rng)
        print(f'p={p}: 1000 skew families (weighted equality {eq}), 175 lane tests, 100 adaptive pivot-slot tests')
    for w in range(3,9):
        A=w*w-1
        q=Fraction(4+4*A,7+8*A)
        assert q==Fraction(4*w*w,8*w*w-1)>Fraction(1,2)
    print('fixed-width coefficient = 4w^2/(8w^2-1), w>=3; all exact')
