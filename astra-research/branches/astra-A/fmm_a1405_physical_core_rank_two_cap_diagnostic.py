"""Exact rank-one/rank-two slice ideals for the 6×8×10 physical core."""
from pathlib import Path
import itertools as it,json,time
import sympy as sp

def main():
 H=json.loads(Path('FMM-A1404-projected-physical-core-exact-seeds-result.json').read_text())[-1]
 X={tuple(t):sp.Rational(z)for t,z in H['tensor']};x=sp.symbols('x:10')
 M=sp.zeros(6,8)
 for (i,j,k),z in X.items():M[i,j]+=x[k]*z
 R=[]
 for r in (2,3):
    K=[z for A,B in it.product(it.combinations(range(6),r),it.combinations(range(8),r))if (z:=sp.expand(M.extract(A,B).det()))]
    U=sorted({sp.Poly(z,*x).monic().as_expr()for z in K},key=str)
    t0=time.monotonic();G=sp.groebner(U,*x,domain=sp.QQ,order='grevlex')
    print(r,'minors',len(U),'basis',len(G.exprs),'elapsed',round(time.monotonic()-t0,2),flush=True)
    if r==2:print(G.exprs,flush=True)
    R.append(dict(rank=r-1,eq=list(map(str,G.exprs)),equations=list(map(str,U))))
 with Path('FMM-A1405-physical-core-rank-two-cap-diagnostic-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
