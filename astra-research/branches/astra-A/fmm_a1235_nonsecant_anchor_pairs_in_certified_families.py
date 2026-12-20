"""Common outside-anchor obstruction across the three known complete Q2 families."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1232-independent-mod4-and-linear-nonsecant-families.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
Q=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
L=sp.Matrix(G['lattice_basis']).T
def rk(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def ker(K):
    M=K.nullspace()
    return sp.Matrix.hstack(*M)if M else sp.zeros(K.cols,0)
def cap(X):
    return [rk(sp.Matrix(P)*X)for P in Q['quotient_functionals']]
def meet(U,V):
    U=U[:,list(U.rref()[1])];V=V[:,list(V.rref()[1])]
    K=ker(U.row_join(-V))
    return U*K[:U.cols,:]
Z={}
for t in A:
    if 'linear_family'not in t:continue
    D=sp.Matrix(t['linear_family']).T
    X=[(L*D[:,i]).reshape(15,11)for i in range(D.cols)]
    U=sp.Matrix.hstack(*X);V=sp.Matrix.vstack(*X).T
    c=cap(D)
    assert sum(c)==3 and c.count(1)==3 and rk(U)==3 and rk(V)==2
    Z[t['residue']]=(U,V,[i for i,v in enumerate(c)if v])
O=[]
for i,j in itertools.combinations(sorted(Z),2):
    U,V,_=Z[i];X,Y,_=Z[j]
    A0=meet(U,X);B0=meet(V,Y)
    r=tk=rk(A0)
    s=rk(B0)
    if r and s:
        assert r==s==1
        H=(A0[:,0]*B0[:,0].T).reshape(165,1)
        assert rk(L.row_join(H))==23
        z=dict(edge_pair=[i,j],left_rank=r,right_rank=s,anchor_outside=False,
               anchor_left=[str(a)for a in A0[:,0]],anchor_right=[str(a)for a in B0[:,0]])
    else:z=dict(edge_pair=[i,j],left_rank=r,right_rank=s,anchor_outside=False)
    print(z,flush=True);O.append(z)
with Path('FMM-A1235-certified-high-rank2-anchor-pair-intersections.json').open('x')as file:
    json.dump(dict(cuts={k:v[2]for k,v in Z.items()},pairs=O),file,indent=2);file.write('\n')
