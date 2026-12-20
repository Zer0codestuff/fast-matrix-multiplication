"""Last 4×4×4 core after coloop rigidity and three nested rank-one exchanges."""
import sympy as s,json
from itertools import combinations
from math import comb
from pathlib import Path
from flint import fmpq_mat
x,y,u,w=s.symbols('x y u w');N=s.Matrix([[0,0,x,w],[y+u,-u,0,0],[0,0,y,u],[-x-u,0,-x,-u]])
XX=[N.diff(z) for z in (x,y,u,w)]
def mode(W):return [s.Matrix(W[0].cols,len(W),lambda j,k:W[k][i,j]) for i in range(W[0].rows)]
def ff(X,p):
 n=len(X);b,c=X[0].shape;I=list(combinations(range(n),p));J0=list(combinations(range(n),p+1));D={w:j for j,w in enumerate(J0)};Mat=s.Matrix.zeros(len(J0)*c,len(I)*b)
 for j,I0 in enumerate(I):
  for i in range(n):
   if i in I0:continue
   j0=D[tuple(sorted((*I0,i)))];Mat[j0*c:(j0+1)*c,j*b:(j+1)*b]=(-1)**sum(v<i for v in I0)*X[i].T
 return Mat
O={}
for mm in range(3):
 M=ff(XX,1);cols=list(M.rref()[1]);rows=list(M[:,cols].T.rref()[1]);print(mm,len(cols),flush=True)
 O[str(mm)]={'rank':len(cols),'rows':rows,'cols':cols,'det':str(M[rows,cols].det())};XX=mode(XX)
Path('C-FMM-684-Ballard-case115-final-koszul.json').write_text(json.dumps({'core':str(N),'koszul':O},indent=2))
