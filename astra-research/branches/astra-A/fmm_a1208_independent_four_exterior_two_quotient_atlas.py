"""Verify the plane list and gauge premises before applying A1207's physical identities."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1184-three-external-finite-coefficient-plane-atlas.json'))
G=json.load(open('FMM-A1201-four-exterior-pencil-coefficient-capacity.json'))
H=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
J=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
K=json.load(open('FMM-A1175-independent-disjoint-segre-family-cut-certificate.json'))
Z=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
B=(json.load(open('FMM-A1203-four-exterior-two-quotient-pure-quartics-c0.json'))+
   json.load(open('FMM-A1203-four-exterior-two-quotient-pure-quartics-c12.json')))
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
def dy(a,b):return (sp.Matrix(a)*sp.Matrix(b).T).reshape(165,1)
def cc(M):return sp.Matrix.hstack(*M)
def key(M):return tuple(tuple(str(v)for v in l)for l in row(M).tolist())
W=list(map(rq,A['cut_rows']))
c=rq(A['triples'][0][-1]);T=kk(c)
P=[row(R*T)for R in W]
seen={}
def add(U):
    r=[rank(U)+rank(R)-rank(join(U,R))for R in W]
    if sum(r)>=5:seen[key(U)]=r
pairs=[]
for i,j in itertools.combinations(range(12),2):
    if rank(P[i])+rank(P[j])==rank(join(P[i],P[j])):continue
    M=meet(P[i],P[j]);assert M.rows==1
    w,free=T.T.gauss_jordan_solve(M.T);w=w.subs({v:0 for v in free})
    add(c.col_join(w.T));pairs.append((i,j))
assert pairs==[(2,8),(5,6),(9,10)]
for a in F['finite']:add(rq(a['W']))
for a in F['parametric']:add(rq(a['plane']))
assert seen=={key(rq(a['plane'])):a['cuts']for a in G['qualifying']}
# Reconstruct the exact pure-family subspaces physically.
E=sp.Matrix(Z['lattice_basis']).T
I=list(E.T.rref()[1]);Ei=E[I,:].inv()
V=[cc([dy(u,v)if k==0 else dy(v,u)for v in D])for k,u,D in J['families']]
V += [dy(u,v)for u,v in J['isolated']]
V=[Ei*M[I,:]for M in V]
S=rq(A['S'])
Q=list(map(rq,H['quotient_functionals']))
assert all(q*S==r for q,r in zip(Q,W))
res=[]
for j,(a,b) in enumerate(zip(G['qualifying'],B)):
    U=rq(a['plane']);d=next(U[i,:]for i in range(U.rows)if rank(U[i,:].col_join(c))==2)
    UR=c.col_join(d)
    R=[]
    D=rq(b['gauge']);DR=D[:,:-2];DA=D[:,-2:]
    assert rank(D)==20
    for i,cut in enumerate(K['partition_cuts']):
        Z=meet(U,W[i])
        if Z.rows:
            L=W[i].T.gauss_jordan_solve(Z.T)[0].T*Q[i]
            amp=UR.T.gauss_jordan_solve(Z.T)[0].T
            assert L*DR==sp.zeros(L.rows,DR.cols)
            assert L*DA==amp*sp.diag(*map(sp.Rational,b['amp']))
            for v in cut['families']:R.append(V[v]*kk(L*V[v]))
        else:
            R.extend(V[v]for v in cut['families'])
    all0=cc(R);assert rank(all0)==rank(all0.row_join(DR))==18
    assert rank(D.row_join(S))==20
    res.append(dict(case=j,plane_capacity=5,pure_residual_rank=18,bridge_span_rank=20))
    print(res[-1],flush=True)
with Path('FMM-A1208-independent-four-exterior-two-quotient-atlas.json').open('x')as file:
    json.dump(dict(qualifying=len(seen),through_c=pairs,gauges=res),file,indent=2);file.write('\n')
