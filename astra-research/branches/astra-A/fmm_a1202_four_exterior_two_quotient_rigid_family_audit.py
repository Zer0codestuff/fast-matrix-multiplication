"""Recompute all possible residual dyad subspaces after fixing deficiency rows."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
B=json.load(open('FMM-A1201-four-exterior-pencil-coefficient-capacity.json'))
R=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
K=json.load(open('FMM-A1175-independent-disjoint-segre-family-cut-certificate.json'))
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
def w(X):return [[str(v)for v in t]for t in X.tolist()]
def ker(X):
    V=X.nullspace()
    return sp.Matrix.hstack(*V)if V else sp.zeros(X.cols,0)
def cols(V,n):return sp.Matrix.hstack(*V)if V else sp.zeros(n,0)
def rk(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def dy(u,v):return (sp.Matrix(u)*sp.Matrix(v).T).reshape(165,1)
E=sp.Matrix(G['lattice_basis']).T
I=list(E.T.rref()[1]);Ei=E[I,:].inv()
P=[cols([dy(u,v)if k==0 else dy(v,u)for v in V],E.rows)for k,u,V in R['families']]
P += [dy(u,v)for u,v in R['isolated']]
P=[Ei*W[I,:]for W in P]
S=rq(A['S'])
Q=list(map(rq,F['quotient_functionals']))
W=[P0*S for P0 in Q]
cases=[]
def meet(X,Y):
    Z=ker(X.T.row_join(-Y.T)); return (X.T*Z[:X.rows,:]).T
for i,Case in enumerate(B['qualifying']):
    U=rq(Case["plane"]);S0=S*ker(U)
    Ls={}
    for j,Y in enumerate(W):
        C=meet(U,Y)
        if not C.rows:continue
        Ls[j]=sp.Matrix.vstack(*[W[j].T.gauss_jordan_solve(C[t,:].T)[0].T*Q[j]for t in range(C.rows)])
    L=[None]*len(P)
    for j,G0 in enumerate(K['partition_cuts']):
        for k in G0['families']:
            X=P[k]*ker(Ls[j]*P[k]) if j in Ls else P[k]
            L[k]=X
    M=cols(L,E.cols)
    print(i,'dimensions',[(k,X.cols)for k,X in enumerate(L)if X.cols!=P[k].cols],
         'allowed span',rk(M),'with target',rk(M.row_join(S0)),flush=True)
    vals=[]
    for j,G0 in enumerate(K['partition_cuts']):
        I=G0['families']
        M=cols([X for i,X in enumerate(L)if i not in I],E.cols)
        val=rk(M.row_join(S0))-rk(M);vals.append(val)
        print(j,I,'quot',val,'max',G0['demand']-Case["cuts"][j],flush=True)
    cases.append(dict(cuts=vals,cut_demands=[u['demand']-r for u,r in zip(K['partition_cuts'],Case["cuts"])],residual=[w(X)for X in L],kernel=w(S0),constraints={i:w(X)for i,X in Ls.items()}))
with Path('FMM-A1202-four-exterior-two-quotient-rigid-family-audit.json').open('x')as file:
    json.dump(cases,file,separators=(',',':'));file.write('\n')
