"""Recompute the affine matrix minors and independent scalar-peel verification."""
import itertools as it,json
from pathlib import Path
import sympy as sp

def tensor(U):return {tuple(t):sp.Rational(z)for t,z in U}
def cp(S):
    T={}
    for A in S:
        A=[{i:sp.Rational(z)for i,z in W}for W in A]
        for t in it.product(*(B.keys()for B in A)):
            T[t]=T.get(t,0)+sp.prod(A[h][t[h]]for h in range(3))
    return {t:z for t,z in T.items()if z}
def main():
 H=json.loads(Path('FMM-A1403-physical-nine-packet-core-result.json').read_text())[-1]
 X=tensor(H['tensor'])
 assert cp(H['stock'])==cp(H['seed'])==X
 for R in H['peels']:
    B=[{int(i):sp.Rational(v)for i,v in R['factors'][str(h)].items()}for h in range(3)]
    Y=dict(X)
    for t in it.product(*(W.keys()for W in B)):
        z=Y.get(t,0)-sp.prod(B[h][t[h]]for h in range(3))
        if z:Y[t]=z
        else:Y.pop(t,None)
    for h,u in R['rows']:
        a={int(i):sp.Rational(z)for i,z in u.items()}
        assert sum(z*a.get(i,0)for i,z in B[h].items())
        D={}
        for t,z in Y.items():
            w=(*t[:h],*t[h+1:]);D[w]=D.get(w,0)+z*a.get(t[h],0)
        assert not any(D.values())
    P=[{j:k for k,j in enumerate(W)}for W in R['indices']]
    X={tuple(P[h][t[h]]for h in range(3)):z for t,z in Y.items()if all(t[h]in P[h]for h in range(3))}
 assert X==tensor(H['peeled']) and len(H['peels'])==5
 D=json.loads(Path('FMM-A1404-projected-physical-core-exact-seeds-result.json').read_text())[-1]
 assert any(len(R['terms'])==12 and cp(R['terms'])==X for R in D['seeds'])
 x=sp.symbols('x:10');M=sp.zeros(6,8);A=sp.zeros(10,48)
 for (i,j,k),z in X.items():M[i,j]+=x[k]*z;A[k,8*i+j]=z
 assert A.rank()==10
 Q=json.loads(Path('FMM-A1409-physical-core-quadratic-rank-two-clique-certificate-result.json').read_text())
 assert len(Q['minors'])==6
 for R in Q['minors']:
    p=sp.sympify(R['polynomial'])
    V=[sp.Rational(U['coefficient'])*M.extract(U['rows'],U['cols']).det(method='berkowitz')for U in R['minors']]
    assert all(len(U['cols'])==len(U['rows'])==R['order']for U in R['minors'])
    assert not sp.expand(sum(V)-p)
 with Path('FMM-A1411-independent-physical-core-quadratic-replay-result.json').open('x')as file:
    json.dump(dict(physical_active_slots=H['origin'],peels=5,exact_residual_rank=12,exact_active_rank=17,polynomials=6),file);file.write('\n')
 print('independently verified five peels, both exact seeds, and six minor identities',flush=True)
if __name__=='__main__':main()
