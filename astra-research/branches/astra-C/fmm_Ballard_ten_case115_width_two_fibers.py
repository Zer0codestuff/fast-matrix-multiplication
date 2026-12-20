"""One-parameter fibers for the Case115 width-two core."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json,random
F=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['115:1'];x=s.symbols('x:5');p=s.symbols('p');T=list(map(s.sympify,F['core'])); R=list(map(s.sympify,F['rankone_matrices']));M=sum((w*r for w,r in zip(x,T)),s.zeros(6,6))
sets=[(1,2,3,1,1),(2,1,-1,1,1),(1,-1,2,3,3),(2,3,5,7,7),(1,0,1,1,1),(1,0,1,2,3),(1,3,2,1,-3),(1,-2,3,4,1)]
O={}
for branch,sh in [('I',x[4]+p*x[3]),('II',(1-p)*(x[2]+x[3])+p*x[4])]:
 V=M+sh*R[0];U=[V.diff(z) for z in x];rac=[]
 def make(v):return sum((a*m for a,m in zip(v,U)),s.zeros(6,6))
 rr=random.Random(680);Q=[(tuple(int(k==i) for k in range(5)),tuple(int(k==j) for k in range(5))) for i,j in combinations(range(5),2)]
 Q.extend((tuple(rr.choice((1,0,-1)) for i in range(5)),tuple(rr.choice((1,0,-1)) for i in range(5))) for _ in range(30));q0=[(a,b,make(a),make(b)) for a,b in Q];g=s.S.Zero
 for v in sets:
  S=make(v);d=s.factor(S.det(method='domain-ge'))
  if not d:continue
  A=S.adjugate(method='domain-ge').applyfunc(s.expand)
  for a,b,X,Y in q0:
   Z=(X*A*Y-Y*A*X).applyfunc(s.expand);pairs=set()
   for h in (0,1,-1,2,3):
    K=Z.subs(p,h);J=list(K.rref()[1])[:5]
    if len(J)<5:continue
    I=list(K[:,J].T.rref()[1])[:5];key=(tuple(I),tuple(J))
    if key in pairs:continue
    pairs.add(key);m=s.factor(Z[I,J].det(method='domain-ge'))
    if not m:continue
    before=g;g=s.gcd(m,g)
    if g!=before:rac.append({'base':v,'p':a,'q':b,'rows':I,'cols':J,'poly':str(m),'gcd':str(g)})
   if g==1 or branch=='II' and g and not s.cancel(g/(p-1)**s.Poly(g,p).degree()).free_symbols:break
  print(branch,v,'rank5-gcd',g,flush=True)
  if g==1 or branch=='II' and g and not s.cancel(g/(p-1)**s.Poly(g,p).degree()).free_symbols:break
 O[branch]={'tests':rac,'gcd':str(g)};Path('C-FMM-680-Ballard-case115-width-two-fibers.json').write_text(json.dumps(O,indent=2))
