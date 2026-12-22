"""One fixed Segre ruling per projected block (>=3 quotient points).
Test the global span of all eight legal rectangular support patterns."""
from pathlib import Path
import collections as co,itertools as it,random,json,time
import sympy as sp
from flint import fmpq_mat
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1789_binary_paired_quotient_planes import cfg
U_first=[[[1,0,0,0,0,0],[0,0,0,0,0,1]],[[0,1,0,0,0,0],[0,0,0,1,1,1]],[[1,1,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0]]]
U_second=[[[1,0,0,0,0,0],[0,0,0,0,0,1]],[[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,1,1]],[[1,1,1,0,0,0],[0,0,0,1,0,0]]]
V0=[[[1,0,1,0],[0,1,0,1]],[[0,0,1,0],[0,0,0,1]],[[1,0,0,0],[0,1,0,0]]]
def stack(A,n):
 return sp.Matrix.vstack(*A) if A else sp.zeros(0,n)
def testing(U,V,orient,lines,S):
 X=[]
 for or0,L,A,B in zip(orient,lines,U,V):
    Z=sp.Matrix.hstack(*sp.Matrix([L]).nullspace()).T
    X.append((A,Z*B) if or0 else (Z*A,B))
 A0=[]
 for mask in it.product(range(2),repeat=3):
    A=stack([U0 for i,(U0,V0)in enumerate(X)if mask[i]==0],6)
    B=stack([V0 for i,(U0,V0)in enumerate(X)if mask[i]==1],4)
    for a,b in it.product(A.nullspace(),B.nullspace()):A0.append([q*t for q in a for t in b])
 C=sp.Matrix(A0);r=C.rank()
 return (r,C.col_join(S).rank()==r)
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 W=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text());rr=random.Random(1799);res=[]
 for j,U0 in ((0,U_first),(3,U_second)):
    A=E[j];I=[i for i in W[j]['full_I']if i not in A['I']]
    a={i:Q(q)for i,q in enumerate(A['within_a'])if Q(q)}
    K,M,b,c,n,m=cfg(S,I,A['axis'],a,*A['ordered'])
    S0=sp.Matrix([[sp.Rational(X.get(k,0))for k in range(24)]for X in K])
    U=list(map(sp.Matrix,U0));V=list(map(sp.Matrix,V0))
    assert all((A*sp.Matrix(6,4,X)*B.T).is_zero_matrix for X in S0.tolist()for A,B in zip(U,V))
    R=[]
    for O in it.product(range(2),repeat=3):
       D=[(A,B)[z].rows for A,B,z in zip(U,V,O)]
       eq=[]
       for _ in range(7):
          L=[next(x for x in (tuple(rr.randrange(-2,3)for _ in range(d))for _ in range(999))if any(x))for d in D]
          r,ok=testing(U,V,O,L,S0)
          eq.append([L,r,ok])
       print(A['I'],O,[(r,b)for L,r,b in eq],flush=True);R.append(dict(orientation=O,samples=eq))
    res.append(dict(I=A['I'],tests=R))
 with Path('FMM-A1799-three-segre-windows-rectangular-relaxation-result.json').open('x')as file:json.dump(res,file,indent=2)
if __name__=='__main__':main()
