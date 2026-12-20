"""Global plane capacity paying at least 5: exact finite list from A1198 atlas."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1184-three-external-finite-coefficient-plane-atlas.json'))
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
def w(X):return [[str(v)for v in t]for t in X.tolist()]
def ker(X):
    V=X.nullspace()
    return sp.Matrix.hstack(*V)if V else sp.zeros(X.cols,0)
def rk(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def row(M):return M.rref()[0][:rk(M),:]
def join(*Xs):return sp.Matrix.vstack(*Xs)
def meet(A,B):return ker(join(ker(A).T,ker(B).T)).T
W=list(map(rq,A['cut_rows']))
c=rq(A['triples'][0][-1]);assert c.rows==1
seen={};all_known={}
def add(M,source):
    M=row(M);assert M.rows==2
    P=[rk(meet(M,R))for R in W]
    key=tuple(tuple(r)for r in w(M))
    all_known[key]=dict(plane=w(M),capacity=sum(P),cuts=P,last_source=source)
    if sum(P)>=5:seen[key]=all_known[key]
for z in F['finite']:add(rq(z['W']),z['source'])
for z in F['parametric']:add(rq(z['plane']),'double-single')
# Generic triple c plus a second line. To pay two extra units, the second line
# (mod c) belongs to two of the images of the same cut rowspaces.
J=ker(c)
Q=[row(R*J)for R in W]
sources=[]
for i,j in itertools.combinations(range(len(W)),2):
    K=row(meet(Q[i],Q[j]))
    if K.rows:
        assert K.rows==1
        g=J.T.gauss_jordan_solve(K[0,:].T)[0]
        g=g.subs({v:0 for v in g.free_symbols})
        add(c.col_join(g.T),f'common triple plus {i},{j}')
        sources.append([i,j,w(K)])
print('capacity>=5',len(seen),[(q['capacity'],q['cuts'],q['last_source'])for q in seen.values()],flush=True)
print('through-c sources',[(i,j)for i,j,k in sources],flush=True)
print('max plane capacity',max(q['capacity']for q in seen.values()),flush=True)
with Path('FMM-A1201-four-exterior-pencil-coefficient-capacity.json').open('x')as file:
    json.dump(dict(qualifying=list(seen.values()),c_quotient_intersections=sources,finite_seed_capacities=list(all_known.values())),
             file,separators=(',',':'));file.write('\n')
