"""Case119 shifted core: triangular width-one obstruction and fixed degenerate core."""
from pathlib import Path
from itertools import combinations
from math import comb
import sympy as s,json
from flint import fmpq_mat
J=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['119:1'];T=list(map(s.sympify,J['core'])); R=list(map(s.sympify,J['rankone_matrices']));x,y,z,t,a,b=s.symbols('x y z t a b');X=[x,y,z,t];M=sum((x0*M0 for x0,M0 in zip(X,T)),s.zeros(6,6))+a*R[0]+b*R[1];M=M[[0,1,3,2,4,5],:]
assert M[:3,3:]==s.zeros(3,3);A=M[:3,:3];B=M[3:,3:];V=[B.diff(w) for w in X];Q=B.subs({x:1,y:0,z:0,t:1});Qinv=Q.inv()
W=s.Matrix.hstack(*[(V[i]*Qinv*V[j]-V[j]*Qinv*V[i])*Qinv for i,j in combinations(range(4),2)])
cc=list(W.rref()[1]);det=None
detA=s.factor(A.det(method='domain-ge'));print('bottom commutator columns',cc,'det',det, 'detA',detA,flush=True)
B0=(s.expand(detA.subs({a:t,b:0})));assert B0==0
N=M.subs({a:t,b:0})[1:,:];U=[N.diff(w) for w in X]
def rb(M):return fmpq_mat([[str(z) for z in row] for row in M.tolist()]).rank()
def mode(W):return [s.Matrix(W[0].cols,len(W),lambda j,k:W[k][i,j]) for i in range(W[0].rows)]
def ff(X,p):
 n=len(X);b,c=X[0].shape;I=list(combinations(range(n),p));J0=list(combinations(range(n),p+1));D={w:j for j,w in enumerate(J0)};Mat=s.Matrix.zeros(len(J0)*c,len(I)*b)
 for j,I0 in enumerate(I):
  for i in range(n):
   if i in I0:continue
   j0=D[tuple(sorted((*I0,i)))];Mat[j0*c:(j0+1)*c,j*b:(j+1)*b]=(-1)**sum(v<i for v in I0)*X[i].T
 return rb(Mat)
S0={}
for mm in range(3):
 res=[]
 for p0 in range(1,len(U)//2+1):
  r=ff(U,p0);c0=comb(len(U)-1,p0);res.append([p0,r,c0]);print(mm,p0,r,c0,flush=True)
 S0[str(mm)]=res;U=mode(U)
Path('C-FMM-674-Ballard-case119-block-extension.json').write_text(json.dumps({'bottom_cols':cc,'bottom_det':str(det),'top_det':str(detA),'exceptional_core':str(N),'koszul':S0},indent=2))
