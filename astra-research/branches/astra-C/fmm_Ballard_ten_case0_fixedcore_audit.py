"""Small algebraic checks for the fixed 4×4×5 slice-exchange obstruction."""
from pathlib import Path
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['0:0'];T=list(map(s.sympify,C['core'])); R=list(map(s.sympify,C['rankone_matrices']));x,y,z,t=s.symbols('x y z t')
M=sum((v*Q for v,Q in zip((x,y,z,t),T)),s.zeros(5,6))-y*R[0]-z*R[2]
N=M[[0,1,3,4],[0,2,3,4,5]]
p,r,v,w,ss=s.symbols('p r v w s0');vec=s.Matrix([ss,r,p,v+w,w]);U=N*vec
assert s.expand(U[0]-(z*r-x*w))==0
assert s.expand(U[1]-(x*p+z*v))==0
assert s.expand(U[2]-(t*r-y*ss))==0
assert s.expand(U[3]-((x-y)*p+t*v-x*w))==0
A,B,a0,a1,a2,b0,b1,b2=s.symbols('A B a0 a1 a2 b0 b1 b2');Q=s.Matrix([[B,0,r,0],[p,0,v,0],[0,A,0,r],[p+B,-p,0,v]])
assert s.expand(Q.det(method='domain-ge')-(B*v-r*p)*(A*v+r*p))==0 or s.expand(Q.det(method='domain-ge')+(B*v-r*p)*(A*v+r*p))==0
D=(B*v-r*p).subs(B,b0*r+b1*p+b2*v);H=s.hessian(D,(r,p,v));assert s.expand(H.det()-2*(b0*b1+b2))==0 or s.expand(H.det()+2*(b0*b1+b2))==0
J=Q.subs(B,b0*r+b1*p-b0*b1*v).subs(r,b1*v);assert all(s.expand(z)==0 for z in J[0,:]-b1*J[1,:])
S=s.Matrix.vstack(J.diff(p),J.diff(v));rowidx=[1,3,5,7];d=s.factor(S[rowidx,:].det(method='domain-ge'));assert d in (1,-1)
print('det',s.factor(Q.det(method='domain-ge')),'Hdet',s.factor(H.det()),'minor',d,flush=True)
Path('C-FMM-671-Ballard-case0-fixedcore-audit.json').write_text(json.dumps({'fixedcore':str(N),'rank5_obstruction':{},'core4det':str(s.factor(Q.det(method='domain-ge'))),'hessian':str(s.factor(H.det())),'kernel_minor':[rowidx,str(d)]},indent=2))
