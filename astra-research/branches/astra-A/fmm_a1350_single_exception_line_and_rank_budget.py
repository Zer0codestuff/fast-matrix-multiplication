"""Close all residual affine directions apart from one known line by univariate minor gcd."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from fmm_a1334_independent_spectral_pin_replay import readtensor,project,reductions
from fmm_a1339_width12_correct_dual_symbolic_hyperplane import project as symbolic_project

def det(M,I,J,u):
   D=sp.QQ.poly_ring(u)
   A=DomainMatrix.from_Matrix(M.extract(I,J)).convert_to(D)
   return sp.Poly(D.to_sympy(A.det()),u)

def main():
 H=json.loads(Path('FMM-A1345-normalized-chart-stabilizer-elimination-result.json').read_text())
 R=next(r for r in H if (r['h'],*r['ab'])==(2,0,0))
 T=json.loads(Path('FMM-A1349-normalized-chart-affine-cover-result-200.json').read_text())['certificate']
 u4,u5=sp.symbols('u4 u5');S=dict(u0=-sp.Rational(1,2),u2=0)
 def verify_open(C):
    if C['status']=='open':
        W={sp.Symbol(v):sp.sympify(e)for v,e in C['trace']}
        for v,e in tuple(W.items()):W[v]=e.subs(W)
        for v,e in S.items():assert W[sp.Symbol(v)]==e
        assert (u4*u5).subs(W)==0
    for A in C.get('children',[]):verify_open(A)
    if 'child'in C:verify_open(C['child'])
 verify_open(T)
 B=sp.zeros(*R['size'])
 for i,j,z in R['residual']:B[i,j]=sp.sympify(z)
 n=46-R['pivots'];L=[]
 for u,v in [(u4,u5),(u5,u4)]:
    M=B.subs(S).subs(v,0);g=sp.Poly(0,u);Z=[]
    for z in [1,-1,2,-2,sp.Rational(-1,2),sp.Rational(1,2),3]:
        A=M.subs(u,z);I=list(A.T.rref()[1])[:n]
        J=list(A[I,:].rref()[1]);assert len(I)==len(J)==n
        p=det(M,I,J,u);g=sp.gcd(g,p)
        Z.append(dict(rows=I,cols=J,poly=str(p.as_expr()),gcd=str(g.as_expr())))
        print(u,z,sp.factor(p.as_expr()),'GCD',sp.factor(g.as_expr()),flush=True)
        if sp.Poly(g,u).monoms()==[(g.degree(),)]:break
    assert sp.Poly(g,u).monoms()==[(g.degree(),)] and g.degree()>0
    L.append(dict(variable=str(u),minors=Z,gcd=str(g.as_expr())))

 H=json.loads(Path('FMM-A1336-common-line-substitution-result.json').read_text())['51'][0]
 X=readtensor(H['residual']);d=H['residual_shape'];h=2
 ell=[-1,0,0,0,-1,1,0];c=[-sp.Rational(1,2),0,0,0,0,sp.Rational(1,2),0]
 assert sum(a*b for a,b in zip(ell,c))==1
 W=sp.Matrix(d[0],d[1],lambda i,j:sum(ell[k]*X.get((i,j,k),0)for k in range(d[2])))
 i=list(W.T.rref()[1]);j=list(W[i,:].rref()[1]);p=W.extract(i,j).det()
 assert len(i)==len(j)==4 and p
 Y,x,J=symbolic_project(X,d,h,ell);V={t:p for t,z in Y.items()if (p:=z.subs(dict(zip(x,[c[i]for i in J]))))}
 _,dims=reductions(V)
 print('contraction rank',W.rank(),'minor',W.extract(i,j).det(),'projected dims',list(map(len,dims)),flush=True)
 assert len(dims[0])==8
 F=dict(line_minors=L,contract_minor=dict(rows=i,cols=j,det=str(W.extract(i,j).det())),projected_dims=list(map(len,dims)),unique_outside=list(map(str,c)))
 with Path('FMM-A1350-single-exception-line-and-rank-budget-result.json').open('x')as file:json.dump(F,file,indent=2);file.write('\n')
if __name__=='__main__':main()
