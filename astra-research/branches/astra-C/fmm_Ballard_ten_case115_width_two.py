"""Case115 after one rank-one exchange: width-two full commutator forces small top block."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['115:1'];x=s.symbols('x:5');a=s.symbols('a:5');T=list(map(s.sympify,C['core'])); R=list(map(s.sympify,C['rankone_matrices']));v=sum((i*j for i,j in zip(x,a)),s.S.Zero)
M=(sum((i*j for i,j in zip(x,T)),s.zeros(6,6))+v*R[0])[[0,1,3,2,4,5],:];A=M[:3,:3];B=M[3:,3:];assert M[:3,3:]==s.zeros(3,3)
U=[A.diff(z) for z in x];V=[B.diff(z) for z in x];O={};E=[];Q=[]
sets=[(1,2,3,1,1),(2,1,-1,1,1),(1,-1,2,3,3),(2,3,5,7,7),(1,0,1,1,1),(-1,2,1,2,2),(2,0,3,-1,-1)]
for qq in sets:
 A0=sum((i*j for i,j in zip(qq,U)),s.zeros(3,3));d=s.factor(A0.det());assert d and not d.free_symbols
 B0=sum((i*j for i,j in zip(qq,V)),s.zeros(3,3));if0=B0.det()
 if not if0:continue
 Da=A0.adjugate();Da=Da.applyfunc(s.expand);Db=B0.adjugate();
 for i,j in combinations(range(5),2):
  D0=V[i]*Db*V[j]-V[j]*Db*V[i]
  if D0.det()==0:continue
  C0=(U[i]*Da*U[j]-U[j]*Da*U[i]).applyfunc(s.expand)
  for yy,zz in product(combinations(range(3),2),repeat=2):
   e=s.expand(C0[list(yy),list(zz)].det())
   if not e:continue
   f=s.Poly(e,*a,domain='QQ').monic().as_expr()
   if f not in E:E.append(f);Q.append({'base':qq,'pair':[i,j],'minor':[yy,zz],'equation':str(f),'det_bottom':str(D0.det())})
 print(qq,'equations',len(E),flush=True)
 gg=s.groebner(E,*a,domain='QQ',order='grevlex');print('basis',list(gg),flush=True);Path('C-FMM-678-Ballard-case115-width-two.json').write_text(json.dumps({'equations':Q,'basis':list(map(str,gg))},indent=2))
 if list(gg)==[1]:break
