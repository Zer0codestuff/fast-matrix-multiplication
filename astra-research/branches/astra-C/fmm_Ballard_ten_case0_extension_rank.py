"""Case0 rank6 core: simultaneous width-one extension requires commutator row/column span ≤3."""
from pathlib import Path
from itertools import combinations,product
import sympy as s,json,random
F=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['0:0'];T=list(map(s.sympify,F['core']));R=list(map(s.sympify,F['rankone_matrices']));x,y,z,t,h,q=s.symbols('x y z t h q');b0=s.symbols('b:4');X=[x,y,z,t];Q0=sum((x0*M0 for x0,M0 in zip(X,T)),s.zeros(5,6));eta=s.symbols('eta')
cases={'h-nonzero':(-h*t-q*y,t+(q-1)*y/h,(1/q-1)*x+(h/q-1)*z,[h,q]),'h-zero':(-y,sum(w*z for w,z in zip(b0,X)),-z,list(b0))}
O={};rng=random.Random(669)
for k,(a,b,c,pars) in cases.items():
 M=(Q0+a*R[0]+b*R[1]+c*R[2])[:,[0,2,3,4,5]].applyfunc(s.expand)
 MS=[M.diff(w) for w in X];es=[];cert=[]
 for xx in [(1,1,1,1),(1,1,2,-1),(1,2,-1,3),(2,1,-1,2),(1,2,1,3),(1,-1,2,3),(2,3,5,7)]:
  B=sum((zz*mm for zz,mm in zip(xx,MS)),s.zeros(5,5));bd=s.factor(B.det(method='domain-ge'))
  if not bd:continue
  A=B.adjugate(method='domain-ge').applyfunc(s.cancel);
  # Multiply by denominator only after block product to keep primitive sparse expressions.
  C=[(MS[i]*A*MS[j]-MS[j]*A*MS[i]).applyfunc(s.cancel) for i,j in combinations(range(4),2)];
  for orientation in (0,1):
   U=s.Matrix.hstack(*C) if orientation==0 else s.Matrix.vstack(*C).T
   pts=[(1,1),(1,2),(2,1),(-1,1),(1,-1),(-1,-1),(2,3)] if k=='h-nonzero' else [tuple(rng.choice((0,-1,1,2)) for p in pars) for j in range(12)]
   seen=set()
   for vv in pts:
    V=U.subs(dict(zip(pars,vv)));I=list(V.T.rref()[1])[:4]
    if len(I)<4:continue
    J=list(V[I,:].rref()[1])[:4];ny=(tuple(I),tuple(J))
    if ny in seen:continue
    seen.add(ny);d0=s.factor(s.fraction(s.cancel(U[I,J].det(method='domain-ge')))[0])
    if not d0:continue
    es.append(d0);cert.append({'base':xx,'orientation':orientation,'rows':I,'cols':J,'poly':str(d0)})
  B0=s.groebner(es+([1-eta*h*q] if k=='h-nonzero' else []),eta,*pars,domain='QQ',order='grevlex');print(k,xx,'det',bd,'equations',len(es),'basis',list(B0),flush=True)
  O[k]={'certificates':cert,'basis':list(map(str,B0))};Path('C-FMM-669-Ballard-case0-extension.json').write_text(json.dumps(O,indent=2))
  if list(B0)==[1]:break
