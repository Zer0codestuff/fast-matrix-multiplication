"""Case0, nonconcise shifted cores, exact Koszul p=1 parameter tests."""
from pathlib import Path
from itertools import combinations
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['0:0']
T=list(map(s.sympify,C['core']));R=list(map(s.sympify,C['rankone_matrices']));x,y,z,t,h,q=s.symbols('x y z t h q');b0=s.symbols('b:4');X=[x,y,z,t];Q0=sum((x0*M0 for x0,M0 in zip(X,T)),s.zeros(5,6))
cases={'h-nonzero':(-h*t-q*y,t+(q-1)*y/h,(1/q-1)*x+(h/q-1)*z,[h,q]),'h-zero':(-y,sum(w*z for w,z in zip(b0,X)),-z,list(b0))}
O={}
for k,(a,b,c,pars) in cases.items():
 M=Q0+a*R[0]+b*R[1]+c*R[2];y0=0 if k=='h-zero' else h;q0=1 if k=='h-zero' else q
 assert not any((M*s.Matrix([-q0,1,y0,q0-1,q0-y0,q0])).applyfunc(s.expand))
 U=M[:,[0,2,3,4,5]];Ts=[U.diff(v) for v in X];I=list(combinations(range(4),1));J=list(combinations(range(4),2));J0={j:i for i,j in enumerate(J)};B=s.zeros(30,20)
 for i,(l,) in enumerate(I):
  for j in range(4):
   if j==l:continue
   v=J0[tuple(sorted((j,l)))];B[5*v:5*(v+1),5*i:5*(i+1)]=(-1)**int(l<j)*Ts[j].T
 es=[];test=[]
 from random import Random
 rr=Random(668);vs=([tuple((j,l)) for j in (-2,-1,1,2,3) for l in (-2,-1,1,2,3)] if k=='h-nonzero' else [tuple([0]*4)]+[tuple(rr.choice((0,-1,1,2)) for p in pars) for i in range(25)])
 for zz in vs:
  B0=B.subs(dict(zip(pars,zz)),simultaneous=True);C=list(B0.rref()[1])[:19]
  if len(C)<19:continue
  L=list(B0[:,C].T.rref()[1])[:19];key=(L,C)
  if key in test:continue
  test.append(key);det=s.factor(s.fraction(s.cancel(B[L,C].det(method='domain-ge')))[0])
  if det and det not in es:es.append(det)
  if es:
   ys=s.symbols('eta');G=s.groebner(es+([1-ys*h*q] if k=='h-nonzero' else []),ys,*pars,domain='QQ',order='grevlex')
   if list(G)==[1]:break
 print(k,'minors',list(map(str,es)),'basis',list(G) if es else [],flush=True)
 O[k]={'minors':list(map(str,es)),'pivots':test,'basis':list(map(str,G)) if es else []};Path('C-FMM-668-Ballard-case0-shift-koszul.json').write_text(json.dumps(O,indent=2))
