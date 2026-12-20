"""Independent exact rank-one partial obstruction for two exceptional anchors in case 276."""
from pathlib import Path
from itertools import combinations,product
import json
from sympy import Matrix,expand,groebner,symbols
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
D=json.loads(Path('C-FMM-612-Ballard-case276-simple-chart.json').read_text())['276'][0]
T=reconstruction(D);d,b,c=D['dims'];k=D['k'];z=symbols('q:6');s=symbols('f');
O={}
for x in ((0,1,0,-1,0,0,0),(0,1,0,-1,-1,0,0)):
 A=sum((w*q for w,q in zip(x,T)),Matrix.zeros(b,c));assert A.rank()==3
 # Work with genuine nullspace projections, independent of the constructive chart normal form.
 L=Matrix.hstack(*A.T.nullspace()).T;R=Matrix.hstack(*A.nullspace());H0=Matrix([D['hyperplane']]);ww=[sum((u*q for u,q in zip(v,T)),Matrix.zeros(b,c)) for v in H0.nullspace()]
 PR=[(L*M,M*R) for M in ww];N=Matrix([[*list(a),*list(b)] for a,b in PR]);assert N.rank()==6
 LA=sum((a*q for a,(q,w) in zip(z,PR)),Matrix.zeros(L.rows,c));RA=sum((a*w for a,(q,w) in zip(z,PR)),Matrix.zeros(b,R.cols))
 eq=[]
 for M in (LA,RA):
  for i,j in combinations(range(M.rows),2):
   for r,t in combinations(range(M.cols),2):
    q=expand(M[i,r]*M[j,t]-M[i,t]*M[j,r]);q and eq.append(q)
 # Rational samples only propose ell; exact saturation certifies the claim.
 pts=[]
 for q in product((0,-1,1),repeat=6):
  j=next((i for i in range(6) if q[i]),-1)
  if j<0 or q[j]<0:continue
  if any(e.subs(dict(zip(z,q)),simultaneous=True) for e in eq):continue
  pts.append(q)
 V=Matrix(pts);assert V.rank()==5,(x,pts)
 cert=[]
 for a in V.nullspace():
  ell=sum(k*v for k,v in zip(z,a));G=groebner(eq+[1-s*ell],*z,s,domain='QQ',order='grevlex')
  if list(G)==[1]:cert.append(str(ell))
 assert cert,(x,groebner(eq,*z,domain='QQ'))
 G1=groebner(eq,*z,domain='QQ');print(x,'linear forms in radical',cert,'GB',list(G1),flush=True)
 O[str(x)]={'anchor_rank':3,'observation_rank':6,'vanishing_coordinates':cert,'groebner':list(map(str,G1))}
Path('C-FMM-618-Ballard-case276-partial-span-audit.json').write_text(json.dumps(O,indent=2))
