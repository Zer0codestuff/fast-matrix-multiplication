"""Case (2,2) with the exterior pencil invisible at cut 11: the 4 remaining
large-component terms must span the actual common slice kernel, not just cut images."""
import json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1186-three-exterior-double-cut-restrictions.json'))[0]
U=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
def w(X):return [[str(v)for v in t]for t in X.tolist()]
def ker(X):
    V=X.nullspace()
    return sp.Matrix.hstack(*V)if V else sp.zeros(X.cols,0)
def cols(V,n):return sp.Matrix.hstack(*V)if V else sp.zeros(n,0)
def rk(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def meet(A,B):
    K=ker(A.row_join(-B))
    return A*K[:A.cols,:]
def basis(A):return A[:,list(A.rref()[1])]
def dy(u,v):return(sp.Matrix(u)*sp.Matrix(v).T).reshape(165,1)
E=sp.Matrix(G['lattice_basis']).T
I=list(E.T.rref()[1]);Ei=E[I,:].inv()
P=[cols([dy(u,v)if k==0 else dy(v,u)for v in V],E.rows)for k,u,V in U['families']]
P += [dy(u,v)for u,v in U['isolated']]
P=[Ei*W[I,:]for W in P]
S=rq(A['kernel'])
big=[0,2,3,4,5,7,9];other=[j for j in range(len(P))if j not in big]
B=basis(cols([P[i]for i in big],E.cols));C=basis(cols([P[i]for i in other],E.cols))
assert B.cols==11 and C.cols==12 and rk(B.row_join(C))==23
T=(B.row_join(C)).inv()*S
K=basis(B*T[:B.cols,:])
assert K.cols==4
eligible=[j for j in big if j!=2]
R=[meet(P[j],K)for j in eligible]
H=cols(R,E.cols)
r=rk(H)
print('target kernel rank',K.cols,'eligible',[(i,x.cols)for i,x in zip(eligible,R)],'span rank',r,flush=True)
with Path('FMM-A1190-double-double-joint-kernel-rigidity.json').open('x')as file:
    json.dump(dict(large_component=big,off_component_rank=C.cols,target_kernel=w(K),
                   eligible=[[i,w(x)]for i,x in zip(eligible,R)],eligible_rank=r),file,separators=(',',':'));file.write('\n')
