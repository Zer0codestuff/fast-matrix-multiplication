"""Audit three block-commutator minors for the h≠0 shift chart."""
from pathlib import Path
from itertools import combinations
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['0:0'];D=json.loads(Path('C-FMM-669-Ballard-case0-extension.json').read_text())['h-nonzero']['certificates'];T=list(map(s.sympify,C['core'])); R=list(map(s.sympify,C['rankone_matrices']));x,y,z,t,h,q=s.symbols('x y z t h q');X=[x,y,z,t];Q0=sum((x0*M0 for x0,M0 in zip(X,T)),s.zeros(5,6))
M=(Q0+(-h*t-q*y)*R[0]+(t+(q-1)*y/h)*R[1]+((1/q-1)*x+(h/q-1)*z)*R[2])[:,[0,2,3,4,5]].applyfunc(s.expand)
U=[M.diff(x) for x in X];O=[]
for zz in ((1,1,1,1),(1,1,2,-1),(1,2,-1,3)):
 d=next(k for k in D if tuple(k['base'])==zz);B=sum((w*q for w,q in zip(zz,U)),s.zeros(5,5));A=s.Matrix(5,5,lambda i,j:(-1)**(i+j)*s.cancel(B.minor_submatrix(j,i).det(method='domain-ge')))
 W=[(U[i]*A*U[j]-U[j]*A*U[i]).applyfunc(s.cancel) for i,j in combinations(range(4),2)];V=s.Matrix.hstack(*W) if d['orientation']==0 else s.Matrix.vstack(*W).T
 f=s.factor(s.fraction(s.cancel(V[d['rows'],d['cols']].det(method='domain-ge')))[0]);assert s.expand(f-s.sympify(d['poly']))==0
 O.append({'base':zz,'numerator':str(f),'orientation':d['orientation'],'rows':d['rows'],'cols':d['cols']});print(zz,f,flush=True)
 gg=s.groebner([s.sympify(v['numerator']) for v in O]+[1-s.Symbol('e')*h*q],s.Symbol('e'),h,q,domain='QQ',order='grevlex')
assert list(gg)==[1]
Path('C-FMM-672-Ballard-case0-extension-audit.json').write_text(json.dumps({'minors':O,'basis':['1']},indent=2))
