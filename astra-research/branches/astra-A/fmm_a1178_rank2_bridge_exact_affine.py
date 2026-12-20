"""Unique shared coefficient, all remaining dyads' exact allowed subspaces."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpz_mat
def rq(V):return sp.Matrix(V).applyfunc(sp.Rational)
def w(X):return [[str(t)for t in s]for s in X.tolist()]
def cols(V,n):return sp.Matrix.hstack(*V)if V else sp.zeros(n,0)
def basis(X):return X[:,list(X.rref()[1])]
def dy(u,v):return (sp.Matrix(u)*sp.Matrix(v).T).reshape(len(u)*len(v),1)
F=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
A=json.load(open('FMM-A1175-independent-disjoint-segre-family-cut-certificate.json'))
H=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
C=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
E=sp.Matrix(G['lattice_basis']).T
I=list(E.T.rref()[1]);Ei=E[I,:].inv()
L=[cols([dy(u,v)if k==0 else dy(v,u)for v in V],E.rows)for k,u,V in F['families']]
L += [dy(u,v)for u,v in F['isolated']]
P=[Ei*W[I,:]for W in L]
S=rq(C['S'])
assert len(C['triples'])==1 and not C['quads']
i,j,k,W=C['triples'][0]
c=rq(W)
assert c.rows==1
T=cols(c.nullspace(),S.cols)
S0=S*T
p=next(i for i,t in enumerate(c)if t)
a=S[:,p]/c[p]
Q=[rq(R)for R in H['quotient_functionals']]
assert all(Q0*S==rq(R)for Q0,R in zip(Q,C['cut_rows']))
U=[];cut_positions=[]
for t,(a0,q) in enumerate(zip(A['partition_cuts'],Q)):
    f=a0['families'];Y=q*S0
    assert q.rows-Y.rank()==int(t in (i,j,k))
    N=cols(Y.T.nullspace(),q.rows).T
    X=[P[k]*cols((N*q*P[k]).nullspace(),P[k].cols)for k in f]
    U+=X
    cut_positions.append([t,f,[x.cols for x in X]])
B=basis(cols(U,S.rows))
assert B.cols==S0.row_join(B).rank()
assert a.row_join(B).rank()==B.cols+1
print('allowed',cut_positions,'ambient',B.cols,'target0',S0.cols,'bridge codimension',E.cols-B.cols,flush=True)
# These rows are the exact affine equations (coordinate ordering is A1162).
Ann=cols(B.T.nullspace(),B.rows).T
rhs=Ann*a
print('affine rhs',list(rhs),flush=True)
# Display unique native coefficients destroyed by full common-coefficient consistency.
N=cols(Q[j].T.nullspace(),Q[j].cols).T
with Path('FMM-A1178-rank2-bridge-exact-affine.json').open('x')as file:
    json.dump(dict(critical_cuts=[i,j,k],coefficient=w(c),usable=cut_positions,basis=w(B),off=w(a),
                   annihilator=w(Ann),right_hand=w(rhs),S0=w(S0)),file,separators=(',',':'));file.write('\n')
