"""Independent exact controls for C957; no persistent writes beyond stdout."""
import random
from itertools import product
from fmm_C955_incremental_skew_audit import rank,matcols

def piv(A,p):
    cols=matcols(A)
    out=[]; basis=[]
    for i,v in enumerate(cols):
        if rank(basis+[v],p)>len(basis):
            out.append(i);basis.append(v)
    return out

def bilinear_rows(G,X,Y):
    return [[a[i]*b[j] for a in X for b in Y] for i,j in G]

def basis(n,r,p,rng):
    while rank(X:=[[rng.randrange(p) for _ in range(n)] for _ in range(r)],p)!=r:
        pass
    return X

def subset(A,J):
    return [[A[i][j] for j in J] for i in range(len(A))]

def stabilizers(A,p):
    n=len(A[0])
    r=rank(A,p)
    return {m for m in range(1<<n)
       if rank(A+[[x if (m>>j&1) else 0 for j,x in enumerate(a)] for a in A],p)==r}

def graph_case(p,rng,regular):
    n=rng.randrange(5,11);m=n if regular else rng.randrange(5,11)
    D=rng.randrange(2,n)
    if regular:
        perm1=rng.sample(range(n),n);perm2=rng.sample(range(n),n)
        G=[(perm1[i],perm2[(i+a)%n]) for i in range(n) for a in range(D)]
    else:
        G=[(i,j) for i in range(n) for j in range(m) if rng.random()<.55]
    dL=min(sum(i==a for i,j in G) for a in range(n))
    dR=min(sum(j==b for i,j in G) for b in range(m))
    DR=max(sum(j==b for i,j in G) for b in range(m))
    dimX=rng.randrange(1,n+1);dimY=rng.randrange(1,m+1)
    X,Y=basis(n,dimX,p,rng),basis(m,dimY,p,rng)
    px,py=piv(X,p),piv(Y,p)
    G0=[(i,j) for i,j in G if i in px and j in py]
    assert rank(bilinear_rows(G0,X,Y),p)==len(G0)
    assert rank(bilinear_rows(G,X,Y),p)>=len(G0)>=dL*dimX-DR*(m-dimY)
    ident=[[int(i==j) for j in range(n)] for i in range(n)]
    G1=[(i,j) for i,j in G if j in py]
    assert rank(bilinear_rows(G1,ident,Y),p)==len(G1)>=dR*dimY

def stab_case(p,rng):
    n=rng.randrange(3,10);r=rng.randrange(1,n+1)
    while True:
        A=basis(n,r,p,rng)
        if all(any(row[j] for row in A) for j in range(n)): break
    st=stabilizers(A,p)
    blocks=[m for m in st if m and not any(t!=m and t and (t&m)==t for t in st)]
    assert sum(m.bit_count() for m in blocks)==n
    assert len(st)==2**len(blocks)
    keep=[m for m in blocks if rng.randrange(2)] or blocks[:1]
    sel=[j for j in range(n) if any(m>>j&1 for m in keep)]
    Ap=subset(A,sel)
    assert len(stabilizers(Ap,p))==2**len(keep)
    # Any newly purported finer indicator extends to one of the original.
    for mask in stabilizers(Ap,p):
        old=sum((mask>>j&1)<<i for j,i in enumerate(sel))
        assert old in st

if __name__=='__main__':
    rng=random.Random(957)
    for p in (2,3,7,11):
        for i in range(160):graph_case(p,rng,i%2==0)
        for i in range(36):stab_case(p,rng)
        print(f'p={p}: 160 induced-pivot product bounds, 36 exact surviving stabilizer partitions',flush=True)
