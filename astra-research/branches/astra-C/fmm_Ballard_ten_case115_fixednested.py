"""Last fixed shift core of case115 after two further rank-one exchanges."""
from pathlib import Path
from itertools import combinations
from math import comb
import sympy as s,json
from flint import fmpq_mat
F=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['115:1'];x=s.symbols('x:5');T=list(map(s.sympify,F['core'])); R=list(map(s.sympify,F['rankone_matrices']));M=sum((w*r for w,r in zip(x,T)),s.zeros(6,6))+x[4]*R[0]
C0=M[:,4];C1=M[:,1]+M[:,2];assert C0==s.eye(6)[:,2]*x[2] and C1==s.eye(6)[:,1]*(x[2]+x[3]-x[4])
W=M[:,[0,1,3,5]]+C0*s.Matrix([[0,0,0,1]])+C1*s.Matrix([[0,-1,0,-1]]);assert not any((s.Matrix([[-1,1,1,0,0,1]])*W).applyfunc(s.expand));W=W[[0,2,3,4,5],:]
X=[W.diff(w) for w in x];print('matrix',W,flush=True)
def rb(M):return fmpq_mat([[str(z) for z in row] for row in M.tolist()]).rank()
def mode(W):return [s.Matrix(W[0].cols,len(W),lambda j,k:W[k][i,j]) for i in range(W[0].rows)]
def ff(X,p):
 n=len(X);b,c=X[0].shape;I=list(combinations(range(n),p));J0=list(combinations(range(n),p+1));D={w:j for j,w in enumerate(J0)};Mat=s.Matrix.zeros(len(J0)*c,len(I)*b)
 for j,I0 in enumerate(I):
  for i in range(n):
   if i in I0:continue
   j0=D[tuple(sorted((*I0,i)))];Mat[j0*c:(j0+1)*c,j*b:(j+1)*b]=(-1)**sum(v<i for v in I0)*X[i].T
 return rb(Mat)
O={}
for mm in range(3):
 res=[]
 for p0 in range(1,len(X)//2+1):
  r=ff(X,p0);c0=comb(len(X)-1,p0);res.append([p0,r,c0]);print(mm,p0,r,c0,flush=True)
 O[str(mm)]=res;X=mode(X)
Path('C-FMM-683-Ballard-case115-fixednested.json').write_text(json.dumps({'fixed':str(W),'koszul':O},indent=2))
