"""Use the saturated off-diagonal pencil to constrain the four secant terms."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1747_small_core_pin_routes import fixed,fq
from fmm_a1823_affine_near_block_koszul_robustness import rr
def basis(U,V,n):
 A=U.columnspace();B=V.columnspace()
 assert len(A)+len(B)==sp.Matrix.hstack(*A,*B).rank()
 C=[*A,*B]
 for i in range(n):
    w=sp.eye(n)[:,i]
    if sp.Matrix.hstack(*C,w).rank()>len(C):C.append(w)
 return sp.Matrix.hstack(*C),len(A),len(B)
def main():
 D=[]
 for S in json.loads(Path('FMM-A1835-exceptional-near-four-way-flattening-result.json').read_text()):
    A,B,C,D0=[sp.Matrix(M).applyfunc(sp.Rational)for M in S['new']];n,m=A.shape
    L,a,b=basis(B,C,n);R,c,d=basis(B.T,C.T,m);assert a==c and b==d and (a+b)==5
    U=B-C;P=L.inv()*U*R.inv().T
    A=L.inv()*A*R.inv().T;D0=L.inv()*D0*R.inv().T
    K=[A,D0,A.row_join(D0),A.col_join(D0)]
    V=set(it.product(range(a),range(a)))|set(it.product(range(a,a+b),range(a,a+b)))
    masks=[V,V,V|{(i,j+m)for i,j in V},V|{(i+n,j)for i,j in V}]
    sols=[]
    for h,(F,Q)in enumerate(zip(K,masks)):
       Z=fixed(F,Q,4);sols.append(Z)
    print(S['E'],'sizes',a,b,'fixed minors',sols,flush=True)
    D.append(dict(E=S['E'],sizes=[a,b],certs=sols,matrices=[[[str(x)for x in r]for r in F.tolist()]for F in K[:2]]))
 with Path('FMM-A1849-secant-four-completion-obstruction-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
