"""Exact symbolic pencils and exceptional concise singular case after substitution."""
from pathlib import Path
import sympy as s,json
p,q,r,t,k,m,e,v,l,y,z=s.symbols('p q r t k m e v l y z')
g=e-m*r;K=k-m*t+t*t/m
F=s.diag(p*q*r,p*t,v)
G=s.Matrix([[q*g,0,0],[-t*g/m,K,0],[e/m,-t/m,-1]])
H=s.Matrix([[0,l,0],[0,-t,0],[0,0,0]])
out={}
D=s.factor((F+y*G+z*H).det())
assert s.simplify(D-(v-y)*(q*(p*r+g*y)*(t*p+K*y)+z*t*(-q*p*r+g*y*(l/m-q))))==0
out['A_pencil_det']=str(D)
u=s.symbols('g');l0=m*q*(p*r+u*v)/(u*v);K0=-p*t/v
W=[s.simplify(X.subs({k:K0+m*t-t*t/m,l:l0,e:u+m*r}))for X in [F,G,H]]
I,J,B=[s.Matrix([[X[c0,j]for j in range(3)]for X in W])for c0 in range(3)]
S=s.simplify(I+l0/t*J);Q=s.factor((J+y*B+z*S).det())
assert s.simplify(Q+t*v*y*(-u*t+(u+m*r)*y)/m)==0
assert all(s.simplify(x)==0 for x in S[1,:]+S[0,:]/v) and all(s.simplify(x)==0 for x in S[2,:])
out['B_pencil_det']=str(Q)
W=[s.simplify(X.subs(u,-m*r))for X in W]
A0=s.simplify(W[0]+p*W[2]);A1=s.simplify(W[1]-m*W[2])
assert (A0+y*A1).det().expand()==0
# Explicit rational point realizes the surviving local 5-atom packet.
spec={p:s.Rational(3,4),q:1,r:1,t:s.Rational(1,4),m:1,v:1}
E0,E1=[s.Matrix(A.subs(spec))for A in (A0,A1)]
assert E0.rank()==E1.rank()==2
assert s.Matrix.vstack(E0,E1).rank()==s.Matrix.hstack(E0,E1).rank()==3
L=W[0].subs(spec);M=W[1].subs(spec);N=W[2].subs(spec)
Q=s.factor((L+y*M+z*N).det());assert s.factor(Q).subs(y,1)==0 and s.diff(Q,y).subs(y,1).simplify()==0
assert (L+M+z*N)[:2,:2].rank()==1 and (L+M+z*N).rank()==2
out['exceptional_example']={'A_slices':[[list(map(str,row))for row in X.tolist()]for X in (L,M,N)],'determinant':str(Q),'singular_members':[str(E0.tolist()),str(E1.tolist())]}
print(out)
with Path('FMM-A1653-containment-five-slot-pencil-strata.json').open('x')as file:json.dump(out,file,indent=2)
