"""Compute the exact 3×3 pencil of the residual core after the W-side exterior projection."""
from pathlib import Path
from itertools import combinations
import argparse,json,time
import sympy as sp

def main():
 p=argparse.ArgumentParser();p.add_argument('core',type=Path);p.add_argument('grade',type=Path);p.add_argument('out',type=Path);a=p.parse_args();start=time.monotonic();Z=json.loads(a.core.read_bytes());G=json.loads(a.grade.read_bytes());R=[sp.Matrix(6,6,list(map(sp.Rational,v)))for v in Z['core_slice_basis']];H=sp.Matrix(6,6,list(map(sp.Rational,Z['normalization_matrix'])));A=[r*H.inv()for r in R];S=sp.Matrix([list(w)for w in A]);ix=S.rref()[1];SI=S[:,list(ix)].inv()
 def contain(x):
  P=sp.Matrix(1,36,list(x));return P[:,list(ix)]*SI*S==P
 def flat(x):return sp.Matrix(1,36,list(x));
 L=[];old=sp.zeros(6,0)
 candidates=A+[A[i]+h*A[j]for i,j in combinations(range(9),2)for h in (1,-1)]
 for w in candidates:
  if w.rank()!=2:continue
  B=sp.Matrix.hstack(*w.columnspace());R0=sp.Matrix.hstack(old,B);
  if R0.rank()==old.cols+2:old=R0;L.append(B)
  if len(L)==3:break
 assert len(L)==3
 E=[]
 for i in range(3):
  cut=sp.diag(*(int(j//2==i)for j in range(6)));e=old*cut*old.inv();assert contain(e);E.append(e)
 units={}
 for i in range(3):
  for j in range(3):
   X=[E[i]*a0*E[j]for a0 in A];D=sp.Matrix.vstack(*(flat(x)for x in X));assert D.rank()==1;units[i,j]=next(x for x in X if not x.is_zero_matrix)
 F={}
 for i in range(3):
  p0=units[i,0];q0=units[0,i];k=next(j for j,x in enumerate(list(E[0]))if x);s=list(q0*p0)[k]/list(E[0])[k];assert s!=0 and q0*p0==s*E[0];F[i,0]=p0;F[0,i]=q0/s
 F[0,0]=E[0];X=sp.Matrix.hstack(*(F[i,0]*v for i in range(3)for v in E[0].columnspace()));assert X.det()!=0
 for i,j in units:
  y=X.inv()*(F[i,0]*F[0,j])*X;P=sp.zeros(6);P[2*i,2*j]=P[2*i+1,2*j+1]=1;assert y==P
 Wmap=(H.inv()*X).T;u=Z['U_core_coord'];w=Z['W_core_coord'];grpos=G['external_positions'];rows=[sp.Matrix(20,1,[sp.sympify(v)for v in x])for x in G['external_grade_basis']];extcols=[j for j,(i,k)in enumerate(grpos)if i not in u and k not in w];proj=sp.Matrix([[a[j]for a in rows]for j in extcols]);assert proj.rank()==2;K=proj.nullspace();assert len(K)==3;A0=sp.Matrix.hstack(*rows);i0=next(i for i in range(7)if i not in u);pos=[grpos.index([i0,j])for j in w];W0=sp.Matrix.hstack(*[(A0*x)[pos,:]for x in K]);t=sp.Symbol('x1');assert W0.rank()==3
 F=Wmap*W0;G0=sp.Matrix.hstack(*F.T.nullspace());assert G0.shape==(6,3);B0=G0[[0,2,4],:];B1=G0[[1,3,5],:];alpha,beta=sp.symbols('alpha beta');det=sp.factor((alpha*B0+beta*B1).det());assert det!=0;
 with a.out.open('x')as f:json.dump(dict(source=str(a.core),grade=str(a.grade),module_basis=list(map(str,list(X))),W_coordinate_change=list(map(str,list(Wmap))),exterior_interior_W_basis=[[str(x)for x in W0.col(i)]for i in range(3)],pencil_coefficients=[[str(x)for x in B0],[str(x)for x in B1]],homogeneous_pencil_determinant=str(det),elapsed=time.monotonic()-start,scope='For a rational slide the exterior projected pair span is along a single old-U-complement line; its intersection in W_core is 3D. A putative rank18 decomposition with only 8 exterior atoms would have exterior span equal to the exact target span, and projecting W_core along this subspace would leave at most ten pure-core atoms. This file computes the exact 3×3 matrix pencil of the resulting restricted core, without asserting a uniform rank lower before classifying it.'),f,indent=2);f.write('\n')
 print(dict(pencil_det=str(det),elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
