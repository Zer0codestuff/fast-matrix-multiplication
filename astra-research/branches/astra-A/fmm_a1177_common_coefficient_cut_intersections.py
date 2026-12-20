"""The same exterior correction coefficient must serve all deficient cuts."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1175-independent-disjoint-segre-family-cut-certificate.json'))
H=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
B=json.load(open('FMM-A1163-merged-saturated-segre-bank-1.json'))
def dy(u,v):return [a*b for a in u for b in v]
def cols(V,n):return sp.Matrix.hstack(*V)if V else sp.zeros(n,0)
def rq(X):return sp.Matrix(X).applyfunc(sp.Rational)
def w(X):return [[str(t)for t in s]for s in X.tolist()]
def intersect(A,B):
    assert A.cols==B.cols
    N=cols(A.T.row_join(-B.T).nullspace(),A.rows+B.rows)
    return (A.T*N[:A.rows,:]).T
E=sp.Matrix(G['lattice_basis']).T
I=list(E.T.rref()[1]);X=rq(B['bank_coordinates']);Y=rq(B['target_coordinates'])
J=list(X.rref()[1]);D=sp.Matrix([dy(*B['bank'][j])for j in J]).T * X[:,J].inv()
S=E[I,:].inv()*D[I,:]*Y
assert E*S==D*Y
W=[rq(Q)*S for Q in H['quotient_functionals']]
assert [t.rank()for t in W]==[x['demand']for x in A['partition_cuts']]
pairs=[];triples=[];quads=[]
for p,q in itertools.combinations(range(len(W)),2):
    V=intersect(W[p],W[q])
    if not V.rows:continue
    pairs.append([p,q,w(V)])
    for r in range(q+1,len(W)):
        U=intersect(V,W[r])
        if not U.rows:continue
        triples.append([p,q,r,w(U)])
        for s in range(r+1,len(W)):
            T=intersect(U,W[s])
            if T.rows:quads.append([p,q,r,s,w(T)])
print('nonzero pairs',[(p,q,len(V))for p,q,V in pairs],flush=True)
print('nonzero triples',[(p,q,r,len(V))for p,q,r,V in triples],flush=True)
print('nonzero quads',[(p,q,r,s,len(V))for p,q,r,s,V in quads],flush=True)
with Path('FMM-A1177-common-coefficient-cut-intersections.json').open('x')as file:
    json.dump(dict(S=w(S),cut_rows=[w(X)for X in W],pairs=pairs,triples=triples,quads=quads),
         file,separators=(',',':'));file.write('\n')
