"""Exploit Strassen pair-locus rigidity after eliminating gauge-trivial cross edges."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1362_strassen_flag_lift_search import standard
from fmm_a1361_strassen_flag_lift_context import context
from fmm_a1334_independent_spectral_pin_replay import minor
def solve_gauge(Z):
 K=[A[:2,:2]for A in Z];E=[A[6:,6:]for A in Z];M=[A[2:6,2:6]for A in Z]
 X=sp.Matrix(2,4,sp.symbols('p:8'));Y=sp.Matrix(4,2,sp.symbols('q:8'))
 U=sp.Matrix([z for A,K0,M0 in zip(Z,K,M)for z in A[:2,2:6]+K0*X-X*M0])
 V=sp.Matrix([z for A,E0,M0 in zip(Z,E,M)for z in A[2:6,6:]+M0*Y-Y*E0])
 p=next(iter(sp.linsolve(U,list(X))));q=next(iter(sp.linsolve(V,list(Y))))
 ss=sp.Matrix(2,4,p);rr=sp.Matrix(4,2,q)
 assert not any(v.free_symbols for v in [*ss,*rr])
 G=sp.eye(8);G[:2,2:6]=ss;G[2:6,6:]=rr
 A=[G.inv()*V*G for V in Z]
 assert all(V[:2,2:6]==sp.zeros(2,4) and V[2:6,6:]==sp.zeros(4,2)for V in A)
 return A,ss,rr
def strassen_loci():
 S=[tuple(sp.Matrix(list(U))for U in row)for row in standard()]
 R=[]
 for a,b in it.combinations(range(3),2):
    D=[U[a]*U[b].T for U in S]
    P=sp.Matrix.hstack(*(sp.Matrix(list(V))for V in D));assert P.rank()==7
    Q=sp.Matrix([[(D[p]+D[q]).extract(i,j).det()for p,q in it.combinations(range(7),2)]
           for i,j in it.product(it.combinations(range(4),2),repeat=2)])
    assert Q.rank()==21
    R.append(dict(pair=[a,b],dict_minor=minor(P,7),cross_minor=minor(Q,21)))
 return R
def main():
 P=strassen_loci();print('loci',[(z['pair'],z['cross_minor']['det'])for z in P],flush=True);R=[]
 for idx in (3,12):
    Z,M,W,G,F,D=context(idx);A,X,Y=solve_gauge(Z);T=[]
    for j,k in it.product(range(2),repeat=2):
        a=sp.Matrix([V[j,j]for V in A]);b=sp.Matrix([V[6+k,6+k]for V in A])
        h=sp.Matrix([V[j,6+k]for V in A]);C=sp.Matrix.hstack(a,b,h)
        assert sp.Matrix.hstack(a,b).rank()==2
        if C.rank()==3:T.append(dict(pair=[j,k],matrix=[[str(v)for v in z]for z in C.tolist()],minor=minor(C,3)))
    assert T
    R.append(dict(idx=idx,p=[[str(v)for v in x]for x in X.tolist()],q=[[str(v)for v in x]for x in Y.tolist()],tail=T))
    print(idx,'tail obstruction',[(o['pair'],o['minor']['det'])for o in T],flush=True)
 with Path('FMM-A1363-strassen-flag-exact-tail-obstruction-result.json').open('x')as file:json.dump(dict(loci=P,core=R),file,indent=2);file.write('\n')
if __name__=='__main__':main()
