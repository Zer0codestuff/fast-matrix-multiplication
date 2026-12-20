"""Case115: exact width-two commutator minors of the shifted square 6×6 core."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json,random,sys
D=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text());case=sys.argv[1] if len(sys.argv)>1 else '115:1';C=D[case];x=s.symbols('x:5');a=s.symbols('a:5');T=list(map(s.sympify,C['core'])); R=list(map(s.sympify,C['rankone_matrices']));v=sum((i*j for i,j in zip(x,a)),s.S.Zero)
M=sum((i*j for i,j in zip(x,T)),s.zeros(6,6))+v*R[0];U=[M.diff(z) for z in x];O={};E=[];Q=[];rng=random.Random(679);pts=[(0,0,0,0,0),(1,1,1,1,1),(1,-1,0,2,1),(-1,1,2,-1,1),(2,0,-1,1,-1)]
sets=[(1,2,3,1,1),(2,1,-1,1,1),(1,-1,2,3,3),(2,3,5,7,7),(1,0,1,1,1),(-1,2,1,2,2),(2,0,3,-1,-1)]
if case=='115:0':sets=[(1,2,3,1,2),(2,1,-1,1,2),(1,-1,2,3,1),(2,3,5,7,3),(1,0,1,1,1),(-1,2,1,2,1),(2,0,3,-1,3)]
def make(j):
 return sum((v*z for v,z in zip(j,U)),s.zeros(6,6))
pq0=[(tuple(int(k==i) for k in range(5)),tuple(int(k==j) for k in range(5))) for i,j in combinations(range(5),2)]
pq0.extend((tuple(rng.choice((0,-1,1)) for i in range(5)),tuple(rng.choice((0,-1,1)) for i in range(5))) for j in range(30))
PQ=[(p,q,make(p),make(q)) for p,q in pq0]
for qq in sets:
 A0=make(qq);d=s.factor(A0.det());assert d
 Da=A0.adjugate(method='domain-ge').applyfunc(s.expand)
 for p,q,UU,VV in PQ:
  D0=(UU*Da*VV-VV*Da*UU).applyfunc(s.expand);viol=set()
  for w in pts:
   F=D0.xreplace(dict(zip(a,w)));cols=list(F.rref()[1])[:5]
   if len(cols)<5:continue
   rows=list(F[:,cols].T.rref()[1])[:5];key=(tuple(rows),tuple(cols))
   if key in viol:continue
   viol.add(key);e=s.factor(D0[rows,cols].det(method='domain-ge'))
   if not e:continue
   q0=s.Poly(e,*a,domain='QQ').monic().as_expr()
   if q0 not in E:E.append(q0);Q.append({'base':qq,'p':p,'q':q,'minor':[rows,cols],'equation':str(q0),'det_base':str(d)})
  if len(E)>35:break
 print(qq,'equations',len(E),flush=True)
 gg=s.groebner(E,*a,domain='QQ',order='grevlex');print('basis',list(gg),flush=True);Path(f'C-FMM-679-Ballard-case115-width-two-full-{case[-1]}.json').write_text(json.dumps({'equations':Q,'basis':list(map(str,gg))},indent=2))
 if list(gg)==[1]:break
