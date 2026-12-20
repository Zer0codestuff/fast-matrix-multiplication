"""Find fixed projected 2-planes with >=3 assured paid rows in nonforced profiles."""
import itertools,collections,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=[json.load(open('FMM-A1214-four-exterior-fixed-low-deficit-rows.json'))['nonforced'],
   json.load(open('FMM-A1218-four-exterior-more-fixed-low-deficit-rows.json'))['nonforced']]
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
def w(X):return [[str(v)for v in t]for t in X.tolist()]
def ker(X):
    V=X.nullspace()
    return sp.Matrix.hstack(*V)if V else sp.zeros(X.cols,0)
def rank(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def row(M):
    R=M.rref()[0]
    return R[:rank(R),:]
def join(*Xs):return sp.Matrix.vstack(*Xs)
def meet(X,Y):return ker(join(ker(X).T,ker(Y).T)).T
W=list(map(rq,A['cut_rows']))
c=row(W[11]);J=row(meet(W[9],W[10]))
V={}
cl=[]
for i,W0 in enumerate(F):
    for j,X in enumerate(W0):
        C={k:rq(u)for k,r,u in zip(X['I'],X['b'],X['rows'])if len(u)==r}
        if 11 in C and (9 in C or 10 in C) and 9 in X['I'] and 10 in X['I']:
            chosen=[k for k in (9,10)if k in C and row(C[k])==J]
            if chosen:
                if all(rank(join(J,rq(X['rows'][X['I'].index(p)])))==2 for p in (9,10)):
                    cl.append([i,j,'A1187 or triple c']);continue
        L=[(k,v)for k,M in C.items()for v in [row(M)]if v.rows==1]
        found=[]
        for (h,A0),(k,B0) in itertools.combinations(L,2):
            R=row(join(A0,B0))
            if R.rows!=2:continue
            for z,H in C.items():
                if z in (h,k):continue
                P=meet(H,R)
                if not P.rows:continue
                P=P[:1,:]
                L0=tuple(sorted([(h,w(A0)),(k,w(B0)),(z,w(P))],key=lambda t:t[0]))
                key=tuple((a,tuple(tuple(v)for v in vol))for a,vol in L0)
                V.setdefault(key,dict(I=[a for a,_ in L0],rows=[v for _,v in L0],b=[1,1,1],plane=w(R),uses=[]))
                V[key]['uses'].append([i,j]);found.append(key)
        if not found:print('no fixed 3-charge',i,j,X['I'],X['b'],flush=True)
print('projections',len(V),'already closed',cl,flush=True)
with Path('FMM-A1221-three-charge-projections-in-nonforced-atlas.json').open('x')as file:
    json.dump(dict(forced=list(V.values()),already=cl),file,separators=(',',':'));file.write('\n')
