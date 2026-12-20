"""Independent short certificate for the two C661 charts; regenerate raw commutator entries."""
from pathlib import Path
from itertools import combinations
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['239:1']
R=list(map(s.sympify,C['rankone_matrices']));T=list(map(s.sympify,C['core']));u=s.symbols('u:4');v=s.symbols('v:4');a=s.symbols('a')
f=[r for r in R if r.rank()==1];assert len(f)==3
O={}
for side in ('I','II'):
 if side=='I':
  W=[(T[i]+u[i]*R[1]+v[i]*R[2])[:,:6] for i in range(4)];vars=tuple((*u,*v));goals=[u[0]+u[1]-u[2]+u[3]+2,u[0]+u[1]+u[2]+u[3]-sum(v),u[2],sum(v)]
 else:
  W=[(T[i]+(a if i==2 else 0)*R[0]-(1 if i==3 else 0)*R[1]+v[i]*R[2])[:,[0,1,2,3,4,6]] for i in range(4)];vars=(a,*v);goals=[a]
 S=sum(W,s.zeros(6,6))
 A=s.Matrix(6,6,lambda i,j:(-1)**(i+j)*S.minor_submatrix(j,i).det(method='domain-ge'))
 ss={}
 for i,j in combinations(range(4),2):
  E=W[i]*A*W[j]-W[j]*A*W[i]
  for k,t in __import__('itertools').product(range(6),repeat=2):
   z=s.expand(E[k,t]);
   if z:
    p=s.Poly(z,*vars,domain='QQ');ss[p.monic().as_expr()]=[i,j,k,t,str(p.LC())]
 out=[]
 for g in goals:
  p=s.Poly(g,*vars,domain='QQ');q=ss[p.monic().as_expr()];out.append([str(g),q,str(p.LC())]);print(side,str(g),q,flush=True)
 O[side]=out
assert s.expand(s.sympify(O['I'][0][0])-s.sympify(O['I'][1][0])+2*s.sympify(O['I'][2][0])-s.sympify(O['I'][3][0]))==2
Path('C-FMM-662-Ballard-case239-shift-audit.json').write_text(json.dumps(O,indent=2))
