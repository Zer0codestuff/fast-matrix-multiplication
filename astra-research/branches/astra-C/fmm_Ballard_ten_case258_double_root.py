"""Case258 saturated shifted core: specializations required by determinant root multiplicities."""
from pathlib import Path
from itertools import product
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['258:0'];T=list(map(s.sympify,C['core']));R=list(map(s.sympify,C['rankone_matrices']));x=s.symbols('x:5');p=s.symbols('p');Q=sum((u*M for u,M in zip(x,T)),s.zeros(7,7));L=x[2]+x[3]+x[4]
O={}
for side,sh in [('alpha0',(0,p*L+x[4])),('beta0',(p*x[0],x[4]))]:
 M=Q+sum((u*R0 for u,R0 in zip(sh,R)),s.zeros(7,7));d=s.factor(M.det(method='domain-ge'));F=s.factor_list(d,*x,p)[1];print(side,'det',d,flush=True)
 O[side]={'det':str(d),'proofs':[]}
 for g,m in F:
  if p in g.free_symbols or not g.free_symbols:continue
  assert s.Poly(g,*x).total_degree()==1
  xx=next(k for k in x if k in g.free_symbols);y=s.solve(g,xx)[0];X=M.subs(xx,y).applyfunc(s.expand);XX=[k for k in x if k!=xx]
  for orientation in (0,1):
   U=s.Matrix.vstack(*[(X if orientation==0 else X.T).diff(w) for w in XX]);rk=8-m;tests=[];gcd=s.S.Zero
   for v in (1,2,-1,-2,3,4,0,5):
    V=U.subs(p,v);J=list(V.rref()[1])[:rk]
    if len(J)<rk:continue
    I=list(V[:,J].T.rref()[1])[:rk];det=s.factor(U[I,J].det(method='domain-ge'));gcd=s.gcd(det,gcd);tests.append([I,J,str(det)])
    if not gcd or not gcd.free_symbols or not s.cancel(gcd/p**s.Poly(gcd,p).degree()).free_symbols:break
   print(side,str(g),m,orientation,'gcd',gcd,flush=True)
   if gcd and (not gcd.free_symbols or not s.cancel(gcd/p**s.Poly(gcd,p).degree()).free_symbols):
    O[side]['proofs'].append({'hyperplane':str(g),'multiplicity':m,'orientation':orientation,'minors':tests,'gcd':str(gcd)});break
  if O[side]['proofs']:break
 Path('C-FMM-664-Ballard-case258-double-root.json').write_text(json.dumps(O,indent=2))
