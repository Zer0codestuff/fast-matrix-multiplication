"""Independent short verification of case119's nested rank-one exchange."""
from pathlib import Path
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['119:1'];U=list(map(s.sympify,C['core'])); R=list(map(s.sympify,C['rankone_matrices']));x,y,z,t=s.symbols('x y z t')
M=sum((v*Q for v,Q in zip((x,y,z,t),U)),s.zeros(6,6))+t*R[0];assert not any(M[0,:]);N=M[[1,3,2,4,5],:]
D=M[[2,4,5],[3,4,5]];D[2,:]+=D[1,:];D[:,0]-=D[:,2];assert D==s.Matrix([[x,z,0],[y,t,0],[0,0,y-x]])
k0=s.eye(6)[:,2];k1=s.eye(6)[:,5];k2=s.eye(6)[:,1]+k0
KK=[N*k for k in (k0,k1,k2)];assert KK==[s.Matrix([0,t,0,0,0]),s.Matrix([0,0,0,0,y-x]),s.Matrix([z-t,0,0,0,0])]
r,p,q,A,B,C0=s.symbols('r p q A B C');W=r*N[:,0]+p*N[:,3]+q*N[:,4]+A*KK[0]+B*KK[1]+C0*KK[2]
assert (W-s.Matrix([r*(t+x)+C0*(z-t),r*(t+y)+A*t,p*x+q*z,p*y+q*t,-r*(t+x)-p*x-q*t+B*(y-x)])).applyfunc(s.expand)==s.zeros(5,1)
L=s.Matrix.hstack(*[W[:4,0].diff(k) for k in (x,y,z,t)]); d=s.factor(L.det(method='domain-ge'));assert not s.expand(d-(r*q-p*C0)*(r*q-p*(r+A))) or not s.expand(d+(r*q-p*C0)*(r*q-p*(r+A)))
O={}
for name,MM,V in [('right',L.subs({r:0,A:0}),(p,q)),('left',L.subs({q:0,C0:0}).T,(r,p))]:
 P=s.Matrix.vstack(*[MM.diff(v) for v in V]);I=list(P.T.rref()[1]);assert len(I)==4;f=P[I,:].det();assert f in (1,-1)
 O[name]={'rows':I,'minor':str(f)};print(name,I,f,flush=True)
Path('C-FMM-676-Ballard-case119-fixedcore-audit.json').write_text(json.dumps({'exceptional_core':str(N),'nested_det':str(d),'proofs':O},indent=2))
