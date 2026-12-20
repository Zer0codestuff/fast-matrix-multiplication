"""Finite coefficient planes for 4 units of deficit under a 2-dimensional correction."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1183-three-external-coefficient-planes.json'))
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
def w(X):return [[str(v)for v in t]for t in X.tolist()]
def ker(X):
    V=X.nullspace()
    return sp.Matrix.hstack(*V)if V else sp.zeros(X.cols,0)
def rk(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def meet(A,B):
    K=ker(A.T.row_join(-B.T))
    return (A.T*K[:A.rows,:]).T
def can(W):return W.rref()[0][:rk(W),:]
W=list(map(rq,A['cut_rows']))
c=rq(A['triples'][0][-1]);assert c.rows==1
J=can(meet(W[9],W[10]));assert J.rows==2 and rk(J.col_join(c))==2
P={};reject=[]
def add(I,R,source):
    Q=can(sp.Matrix.vstack(*R))
    assert Q.rows==2 and sum(x.rows for x in R)==4
    for i,T in zip(I,R):assert rk(W[i].col_join(T))==W[i].rows
    if all(i in I and rk(R[I.index(i)].col_join(c))==R[I.index(i)].rows for i in [9,10,11]):
        reject.append([I,source])
        return
    K=tuple((i,tuple(tuple(r)for r in w(can(T)))) for i,T in zip(I,R))
    P[K]=dict(cuts=I,rows=[w(can(T))for T in R],W=w(Q),source=source)
# One 2-dimensional cut intersection pins the coefficient plane in that cut.
add([9,10],[J,J],'double-double')
for i,j in [(9,10),(10,9)]:
    # If line at the other large cut is c, all three contain c and A1182 applies.
    # Otherwise span with the c row at cut 11 gives fixed plane J.
    add([i,j,11],[J,sp.Matrix([J[0,:]]),c],'double-single-fixed-placeholder')
    P.pop(next(k for k in P if P[k]['source']=='double-single-fixed-placeholder'))
# Keep those two one-parameter line families separate; any line in J except c is allowed.
param=[dict(cuts=[9,10,11],double=i,free_line=j,plane=w(J),forbidden_line=w(c),fixed11=w(c))for i,j in [(9,10),(10,9)]]
# Four distinct selected lines: relation subspace is 2-dimensional and projects
# nontrivially with rank one in every leg.
for I,(r,rs) in F['all_supported_quartets']:
    T=sp.Matrix.vstack(*[W[i]for i in I])
    K=ker(T.T);assert K.cols==r
    J0=[];j=0;bad=False
    for a in I:
        V=K[j:j+W[a].rows,:]
        J0.append(V);j+=W[a].rows
    if r==2:E=sp.eye(2)
    elif r==3:
        if max(rs)>2:continue
        Ls=[ker(t)for t,z in zip(J0,rs)if z==2]
        E=sp.Matrix.hstack(*Ls)
        assert rk(E)>=2
        if rk(E)>2:continue
        E=E[:,list(E.rref()[1])]
    else:raise AssertionError
    R=[can((V*E).T*W[i])for i,V in zip(I,J0)]
    if not all(rk(q)==1 for q in R):continue
    D=can(sp.Matrix.vstack(*R))
    if D.rows!=2 or len(set(tuple(q)for q in R))!=4:continue
    add(I,R,'four-distinct')
# Exactly one repeat: other two chosen lines split it with both summands nonzero.
# There cannot be two disjoint repeated pairs, because all repeated pairs are
# inside the same three-element set {9,10,11}.
for item in F['repeat_relations']:
    i,j=item['pair']
    for (p,q),C,_,_ in item['remaining_split']:
        C=rq(C);assert C.rows==1
        Y=W[p].T.row_join(W[q].T)
        assert rk(Y)==Y.cols
        z=Y.gauss_jordan_solve(C.T)[0]
        u=(W[p].T*z[:W[p].rows,:]).T;v=(W[q].T*z[W[p].rows:,:]).T
        if not any(u)or not any(v):continue
        add([i,j,p,q],[C,C,u,v],'one-repeat')
print('finite',len(P),[(t['cuts'],t['source'])for t in P.values()],flush=True)
print('parametric',[(q['double'],q['free_line'])for q in param], 'automatic triples',reject,flush=True)
with Path('FMM-A1184-three-external-finite-coefficient-plane-atlas.json').open('x')as file:
    json.dump(dict(finite=list(P.values()),parametric=param,automatic_triple=reject),file,separators=(',',':'));file.write('\n')
