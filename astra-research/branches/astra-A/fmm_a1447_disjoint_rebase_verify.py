"""Exact independently-formed grid rank and full 6³ coefficient replay."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp

def replay(S):
    U=[[[ (int(i),sp.Rational(v))for i,v in W]for W in F]for F in S]
    for k in range(36):
        Z=sp.zeros(36,36)
        for A,B,C in U:
            z=dict(C).get(k,0)
            if z:
                for (i,u),(j,v) in it.product(A,B):Z[i,j]+=z*u*v
        p,q=divmod(k,6);want=sp.zeros(36,36)
        for j in range(6):want[6*q+j,6*j+p]=1
        assert Z==want
    return U
def go():
    R=[]
    for n in (25,24,23,17,16,13):
        p=f'FMM-A1440-external-operand-coverage-{n}.json' if n>=23 else f'FMM-A1436-targeted-third-plus-coverage-{n}.json' if n>=16 else f'FMM-A1422-exact-physical-coverage-{n}.json'
        S=replay(json.loads(Path(p).read_text())['formula']);L=[]
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3;G=co.defaultdict(list)
            for i,F in enumerate(S):G[tuple((j,v/F[h][0][1])for j,v in F[h])].append(i)
            J=[(i,j)for I in G.values()for i,j in it.product(I,repeat=2)]
            D=sp.SparseMatrix(1296,len(J),{(36*r+s,k):u*v for k,(i,j) in enumerate(J)for (r,u),(s,v) in it.product(S[i][a],S[j][b])})
            z=D.to_DM().rank();assert z==len(J)
            L.append(z)
        R.append(dict(packets=n,width=len(S),grid=L,coefficients=36**3));print(R[-1],flush=True)
    with Path('FMM-A1447-disjoint-rebase-verify-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':go()
