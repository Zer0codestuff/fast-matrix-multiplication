"""Verify C654 branch consequences, search constant-coefficient combinations for portable witnesses."""
import json
from pathlib import Path
from sympy import symbols,Poly,QQ,Matrix,sympify,expand,groebner
a=symbols('a:12');z=symbols('z0');O={}
for branch,ff in [('A',[z+1]),('B',[z*a[1],z*a[4],z*a[6],z*a[7],z*a[9],z*(a[10]-1),z*a[0],z*(a[3]-1)])]:
 D=json.loads(Path('C-FMM-654-Ballard-case118-shift-commutators-'+branch+'.json').read_text());ee=list(map(sympify,D['equations']));G=groebner(list(map(sympify,D['basis'])),*a,z,domain='QQ',order='grevlex');assert all(G.reduce(q)[1]==0 for q in ff)
 # Repeat exact branch ideal from the stored RAW commutator entries, rather than trusting its saved basis.
 vr=[u for u in (*a,z) if any(u in p.free_symbols for p in ee)]
 Gr=groebner(ee,*vr,domain='QQ',order='grevlex');assert all(Gr.reduce(q)[1]==0 for q in ff)
 PP=[Poly(q,*vr,domain='QQ').as_dict() for q in ee];f0=[Poly(q,*vr,domain='QQ').as_dict() for q in ff];mm=sorted(set().union(*PP,*f0));U=Matrix([[q.get(m,0) for q in PP] for m in mm]);O[branch]=[]
 for X,tar in zip(f0,ff):
  y=Matrix([X.get(m,0) for m in mm]);o={'target':str(tar),'exact_ideal':True}
  try:
   xx,params=U.gauss_jordan_solve(y);xx=xx.subs({v:0 for v in params});oo=[[i,str(c)] for i,c in enumerate(xx) if c];assert expand(sum(xx[i]*p for i,p in enumerate(ee))-tar)==0;o['linear_certificate']=oo
  except ValueError:pass
  print(branch,tar,'linear terms',len(o.get('linear_certificate',[])),flush=True);O[branch].append(o)
Path('C-FMM-656-Ballard-case118-shift-audit.json').write_text(json.dumps(O,indent=2))
