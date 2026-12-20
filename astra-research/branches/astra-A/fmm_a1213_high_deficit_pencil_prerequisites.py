"""Exact dimension checks used by A1213 (large-component projections and b1)."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1190-double-double-joint-kernel-rigidity.json'))
G=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
H=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
Z=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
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
def meet(X,Y):return kk(join(kk(X).T,kk(Y).T)).T
W=list(map(rq,A['cut_rows']))
V=row(join(W[9],W[10]))
assert V.rows==6 and rank(join(V,W[11]))==6
assert all(rank(meet(V,W[i]))==0 for i in range(9))
assert [(i,j,rank(meet(W[i],W[j])))for i,j in itertools.combinations(range(12),2)if rank(meet(W[i],W[j]))]==[(9,10,2),(9,11,1),(10,11,1)]
S=rq(A['S']);Q=list(map(rq,H['quotient_functionals']))
assert Q[11]*S==W[11]
assert rank(W[11])==1
E=sp.Matrix(Z['lattice_basis']).T
I=list(E.T.rref()[1]);Ei=E[I,:].inv()
side,f,V0=G['families'][2]
def dy(u,v):return (sp.Matrix(u)*sp.Matrix(v).T).reshape(165,1)
P=sp.Matrix.hstack(*[dy(f,u)if side==0 else dy(u,f)for u in V0]);P=Ei*P[I,:]
b1=P*kk(Q[11]*P);assert b1.cols==1
K=rq(F['target_kernel'])
assert rank(K)==4 and rank(K.row_join(b1))==5 and Q[11]*b1==sp.zeros(1,1)
print('six-space row support misses every outside cut; dimension K,b1,K+b1 = 4,1,5',flush=True)
with Path('FMM-A1213-high-deficit-pencil-prerequisites.json').open('x')as file:
    json.dump(dict(big_row_rank=6,big_row_outside_intersections=[0]*9,K=4,disjoint_b1=1),file,indent=2);file.write('\n')
