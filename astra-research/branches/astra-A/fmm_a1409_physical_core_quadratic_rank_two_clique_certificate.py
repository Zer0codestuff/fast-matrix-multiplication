"""Explicit linear combinations of physical-core minors yielding the quotient quadric."""
from pathlib import Path
import itertools as it,json
import sympy as sp

def solve(M,x,r,targets):
    mons=sorted({w for t in targets for w,c in sp.Poly(t,*x).terms()})
    U=[];E=[];seen=set()
    for I,J in it.product(it.combinations(range(M.rows),r),it.combinations(range(M.cols),r)):
        A=M.extract(I,J).det()
        if not A:continue
        P=sp.Poly(A,*x)
        tag=P.monic().as_expr()
        if tag in seen:continue
        seen.add(tag);E.append([I,J,P])
        mons=sorted(set(mons)|set(P.monoms()))
    C=sp.Matrix([[P.coeff_monomial(u)for _,_,P in E]for u in mons])
    W=list(C.rref()[1]);R=[]
    for q in targets:
        b=sp.Matrix([sp.Poly(q,*x).coeff_monomial(u)for u in mons])
        v,p=C[:,W].gauss_jordan_solve(b);assert not p
        a=[dict(rows=E[i][0],cols=E[i][1],coefficient=str(c))for i,c in zip(W,v)if c]
        assert sp.expand(sum(c*E[i][2].as_expr()for i,c in zip(W,v))-q)==0
        R.append(dict(polynomial=str(q),minors=a,order=r))
        print(str(q),'minor count',len(a),flush=True)
    return R
def main():
 H=json.loads(Path('FMM-A1404-projected-physical-core-exact-seeds-result.json').read_text())[-1]
 X={tuple(t):sp.Rational(z)for t,z in H['tensor']};x=sp.symbols('x:10');M=sp.zeros(6,8);A=sp.zeros(10,48)
 for (i,j,k),z in X.items():M[i,j]+=x[k]*z;A[k,8*i+j]=z
 assert A.rank()==10
 B=solve(M,x,2,[x[i]**2 for i in [2,3,4,5]])
 C=solve(M,x,3,[x[2]**3-x[2]*x[5]**2,x[3]*x[5]*(x[2]-x[5])])
 with Path('FMM-A1409-physical-core-quadratic-rank-two-clique-certificate-result.json').open('x')as file:
    json.dump(dict(largest_marginal=10,native_cut=[2,3,4,5],quadric='x3*(x2-x5)',minors=B+C),file,indent=2);file.write('\n')
if __name__=='__main__':main()
