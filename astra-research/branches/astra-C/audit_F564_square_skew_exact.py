"""Independent exact square and quotient-skew counts for F564, no artifact writes."""
from itertools import combinations
from sympy import Matrix, zeros

def mon(i,j):
    return tuple(sorted((i,j)))

M = list(combinations(range(5), 2))
mons = [mon(i,j) for i in range(4) for j in range(i,4)]
mults = [(i,j,k) for i in range(4) for j in range(i,4) for k in range(j,4)]
ix = {a:i for i,a in enumerate(mons)}
ix3 = {a:i for i,a in enumerate(mults)}
Q3 = []
cases = [{}, {(0,0):1}, {(0,0):1,(1,1):1}, {(0,1):1,(2,3):2}, {(0,0):1,(1,1):1,(2,2):1,(3,3):1}]
for coeff in cases:
    q = Matrix([coeff.get(m, 0) for m in mons])
    drop = [] if not coeff else [next(i for i,x in enumerate(q) if x)]
    keep = [i for i in range(10) if i not in drop]
    def proj(col):
        if drop:
            r=drop[0]
            col = col-q*(col[r]/q[r])
        return col.extract(keep,[0])
    Sdim=len(keep)
    pure = Matrix.eye(10)
    cubic_gen = zeros(20, 4)
    for i in range(4):
        for j,m in enumerate(mons):
            cubic_gen[ix3[tuple(sorted((i,*m)))],i]=q[j]
    K = Matrix.hstack(*cubic_gen.columnspace()) if coeff else zeros(20,0)
    # Product map in quotient uses rank modulo Xq; build lifted matrix on basis.
    P = zeros(20, 4*Sdim)
    for row in range(4):
        for j,midx in enumerate(keep):
            P[ix3[tuple(sorted((row,*mons[midx])))], row*Sdim+j]=1
    cols=[]
    for i,j in combinations(range(4),2):
        for k in range(4):
            col = zeros(4*Sdim,1)
            col[i*Sdim:(i+1)*Sdim,0] = proj(pure[:,ix[mon(j,k)]])
            col[j*Sdim:(j+1)*Sdim,0] = -proj(pure[:,ix[mon(i,k)]])
            cols.append(col)
    S = Matrix.hstack(*cols)
    mult_rank=Matrix.hstack(K,P).rank()-K.rank()
    assert S.rank()==20 and 4*Sdim-mult_rank==20
    assert Matrix.hstack(K,P*S).rank()==K.rank()
    print("q coefficients",coeff,"S",Sdim,"rank product",mult_rank,"rank skew",S.rank())
for w in (Matrix([1,0,0,0]), Matrix([1,2,-3,7])):
    S=zeros(4,6)
    for k,(i,j) in enumerate(combinations(range(4),2)):
        S[i,k], S[j,k]=w[j],-w[i]
    assert S.rank()==3
print("Quotient one-line ranks 3 verified on two exact nonzero tuples.")
