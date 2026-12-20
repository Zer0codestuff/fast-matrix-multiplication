"""Necessary fixed-hyperplane common kernels for saturated shifted cores."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json,argparse
PP=argparse.ArgumentParser();PP.add_argument('--case',default='258:0');PP.add_argument('--out',required=True);a=PP.parse_args()
Z=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())[a.case]
T=list(map(s.sympify,Z['core']));R=list(map(s.sympify,Z['rankone_matrices']));d=len(T);nr=len(R);n=T[0].rows;assert T[0].cols==n and Z['target']==n and Z['left_kernel_ub']==Z['right_kernel_ub']==0
x=s.symbols('x:'+str(d));zz=s.symbols('s:'+str(nr));uv=s.symbols('a:'+str(d*nr));Sh=[sum((x[k]*uv[nr*k+j] for k in range(d)),s.S.Zero) for j in range(nr)]
M0=sum((x0*M0 for x0,M0 in zip(x,T)),s.zeros(n,n));M=M0+sum((x0*M0 for x0,M0 in zip(zz,R)),s.zeros(n,n));det=s.factor(M.det(method='domain-ge'));F=s.factor_list(det,*x,*zz)[1];F=[f for f,k in F if f.free_symbols<=set(x) and s.Poly(f,*x).total_degree()==1];print(a.case,'fixed',F,flush=True)
eq=[];meta=[]
for f in F:
 p=next(z for z in x if z in f.free_symbols);sol=s.solve(f,p)[0];xs=[z for z in x if z!=p];MM=M.subs(dict(zip(zz,Sh)),simultaneous=True).subs(p,sol);M00=M0.subs(p,sol)
 for side in ('left','right'):
  N=(MM.T if side=='left' else MM);N0=M00.T if side=='left' else M00;G=[Q.T if side=='left' else Q for Q in R];A=[]
  for U in G:
   j=next(j for j in range(n) if any(U[:,j]));A.append(U[:,j])
  A=s.Matrix.hstack(*A);B=s.Matrix.hstack(*A.T.nullspace()).T
  C=s.Matrix.vstack(*[(B*N0).diff(z) for z in xs]);K=C.nullspace();d0=len(K)
  if not d0:jj=[s.S.One]
  else:
   U=s.Matrix.hstack(*K);P=s.Matrix.hstack(*s.Matrix.hstack(A,s.eye(n)).columnspace()).inv()[:A.rank(),:];QQ=s.Matrix.vstack(*[(P*N*U).diff(z) for z in xs]);rows=list(dict.fromkeys(r for r in map(tuple,QQ.tolist()) if any(r)))
   jj=[]
   for V in combinations(rows,d0):
    q=s.expand(s.Matrix(V).det(method='domain-ge'))
    if q:
     qq=s.Poly(q,*uv,domain='QQ').monic().as_expr()
     if qq not in jj:jj.append(qq)
  meta.append({'hyperplane':str(f),'side':side,'candidate_kernel_dimension':d0,'equations':list(map(str,jj))})
  print(str(f),side,'initial kernel',d0,'equations',list(map(str,jj)),flush=True);eq.extend(jj)
J=s.groebner(eq,*uv,domain='QQ',order='grevlex');print('basis',list(J),flush=True)
Path(a.out).write_text(json.dumps({'case':a.case,'det':str(det),'tests':meta,'basis':list(map(str,J))},indent=2))
