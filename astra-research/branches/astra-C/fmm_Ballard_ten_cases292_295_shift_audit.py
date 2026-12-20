"""Portable exact checks for line-rank constraints in the 292/295 shifted cores."""
from pathlib import Path
from itertools import combinations
from math import comb
import sympy as s,json
from flint import fmpq_mat
J=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text());x=s.symbols('x:4');a,b=s.symbols('a b');k=s.symbols('k:7')
O={}
def rb(M):return fmpq_mat([[str(z) for z in row] for row in M.tolist()]).rank()
def ff(X,p):
 n=len(X);b,c=X[0].shape;I=list(combinations(range(n),p));J0=list(combinations(range(n),p+1));D={w:j for j,w in enumerate(J0)};Mat=s.Matrix.zeros(len(J0)*c,len(I)*b)
 for j,I0 in enumerate(I):
  for i in range(n):
   if i in I0:continue
   j0=D[tuple(sorted((*I0,i)))];Mat[j0*c:(j0+1)*c,j*b:(j+1)*b]=(-1)**sum(v<i for v in I0)*X[i].T
 if n==4 and p==1:
  D0=s.Matrix(Mat);r0=list(D0.rref()[1]);l0=list(D0[:,r0].T.rref()[1]);d=s.factor(D0[l0,r0].det(method='domain-ge'))
  assert len(r0)==len(l0)==22 and d!=0
  global WIT
  WIT={'rows':l0,'columns':r0,'determinant':str(d)}
 return rb(Mat)
for z in ('292:0','295:0'):
 D=J[z];T=list(map(s.sympify,D['core']));R=list(map(s.sympify,D['rankone_matrices']));M=sum((v*Q for v,Q in zip(x,T)),s.zeros(7,6))+a*R[0]+b*R[1];L=s.Matrix([k])*M
 E=L[2]-L[4];F=L[3]-L[5]
 if z=='295:0':
  assert s.expand(E-(k[6]-k[5])*(x[1]-x[2]))==0
  assert s.expand(F-(k[2]+k[5]-k[3]-k[6])*x[1]-(k[2]-k[3])*x[3])==0
  MM=M.subs({a:-x[0],b:-x[0]});assert not any(MM[0,:]);N=MM[1:,:]
  X=[N.diff(w) for w in x];V=[s.Matrix(6,4,lambda j,l:X[l][i,j]) for i in range(6)];W=[s.Matrix(4,6,lambda j,l:X[j][l,i]) for i in range(6)]
  vals=[]
  for i,Y in enumerate((X,V,W)):
   for p in (1,2,3):
    if p>len(Y)//2:continue
    r=ff(Y,p);c0=comb(len(Y)-1,p);vals.append([i,p,r,c0]);print(z,i,p,r,c0,flush=True)
  O[z]={'identities':[str(s.factor(E)),str(s.factor(F)),str(s.factor(L[4]))],'exceptional_core':str(N),'koszul':vals,'pivot':WIT}
 else:
  assert s.expand(L[5]-(k[0]+k[3]+k[6])*x[0])==0
  print(z,'key forms',s.expand(L[0]+L[1]),s.expand(L[2]+L[3]),s.expand(L[4]),flush=True)
  O[z]={'identities':[str(s.expand(L[0]+L[1])),str(s.expand(L[2]+L[3])),str(s.expand(L[4])),str(s.expand(L[5]))]}
Path('C-FMM-666-Ballard-cases292-295-shift-audit.json').write_text(json.dumps(O,indent=2))
