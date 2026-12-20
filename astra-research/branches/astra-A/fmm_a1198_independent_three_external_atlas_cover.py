"""Independent exact coverage of four deficit units in a two-dimensional row plane."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1184-three-external-finite-coefficient-plane-atlas.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
def kk(M):
    q=M.nullspace()
    return sp.Matrix.hstack(*q)if q else sp.zeros(M.cols,0)
def rank(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def row(M):
    R=M.rref()[0]
    return R[:rank(R),:]
def join(*Xs):return sp.Matrix.vstack(*Xs)
def perp(M):return kk(M).T
def meet(A,B):return perp(join(perp(A),perp(B)))
def key(I,R):
    return tuple(sorted((i,tuple(tuple(str(x)for x in r)for r in row(t).tolist()))for i,t in zip(I,R)))
W=list(map(rq,A['cut_rows']))
J=meet(W[9],W[10]);c=meet(W[10],W[11])
pairs=[(i,j)for i,j in itertools.combinations(range(12),2)if rank(meet(W[i],W[j]))]
assert pairs==[(9,10),(9,11),(10,11)]
assert J.rows==2 and c.rows==1 and rank(meet(c,W[9]))==1
expected={key(z['cuts'],list(map(rq,z['rows'])))for z in F['finite']}
seen={key([9,10],[J,J])}
# Demand (2,1,1): both singletons must be among pairwise-overlapping cuts.
# If the first singleton's row != c, span with c fills J; else A1182 applies.
assert set(tuple(z['cuts'])for z in F['parametric'])=={(9,10,11)}
assert {(z['double'],z['free_line'])for z in F['parametric']}=={(9,10),(10,9)}
R=0;T=0
for I in itertools.combinations(range(12),4):
    V=join(*[W[i]for i in I])
    X=kk(V.T)
    if X.cols<2:continue
    ys=[];r=0
    for i in I:
        ys.append(X[r:r+W[i].rows,:]);r+=W[i].rows
    rs=[rank(z)for z in ys]
    if not all(rs)or any(z> X.cols-1 for z in rs) and X.cols>2:continue
    # Need a 2-plane inside a relation kernel on all four selected distinct lines.
    # A two-dimensional total kernel is forced, or projection rank-two specifies
    # lines that must all lie inside the wanted relation plane.
    R+=1
    assert X.cols in (2,3)
    if X.cols==2:K=sp.eye(2)
    else:
        K=sp.Matrix.hstack(*[kk(z)for z,q in zip(ys,rs)if q==2])
        assert rank(K)>=2
        if rank(K)>2:continue
        K=K[:,list(K.rref()[1])]
    U=[row((z*K).T*W[i])for z,i in zip(ys,I)]
    if not all(u.rows==1 for u in U):continue
    if any(rank(join(a,b))!=2 for a,b in itertools.combinations(U,2)):continue
    assert rank(join(*U))==2
    T+=1;seen.add(key(I,U))
assert T==0
for i,j in pairs:
    Z=meet(W[i],W[j])
    for p,q in itertools.combinations((v for v in range(12)if v not in (i,j)),2):
        X=meet(Z,join(W[p],W[q]))
        assert rank(meet(W[p],W[q]))==0
        if not X.rows:continue
        assert X.rows==1
        Y=join(W[p],W[q]);v=Y.T.gauss_jordan_solve(X.T)[0]
        u0=(W[p].T*v[:W[p].rows,:]).T
        u1=(W[q].T*v[W[p].rows:,:]).T
        if not any(u0) or not any(u1):continue
        seen.add(key([i,j,p,q],[X,X,u0,u1]))
assert seen==expected and len(seen)==10
O=dict(finite=len(seen),parametric=2,nonzero_pair_intersections=pairs,four_distinct_survivors=T,
       all_four_cut_subsets=495)
print(O,flush=True)
with Path('FMM-A1198-independent-three-exterior-atlas-cover.json').open('x')as file:
    json.dump(O,file,indent=2);file.write('\n')
