"""Verify the symbolic reduction pencil for all two-common exterior coefficients."""
from pathlib import Path
import itertools as it,json
import sympy as s
y,z,a,b,c,t,k,p,q,r=s.symbols('y z a b c t k p q r')
F=s.Matrix([[p*q*r,0,0],[0,t*p,c],[0,0,0]])
G=s.Matrix([[0,t*q,0],[t*r,k,-t],[b,-t,0]])
H=s.Matrix([[0,a,0],[0,-t,0],[0,0,0]])
D=s.factor((F+y*G+z*H).det())
assert s.expand(D-y*(c-t*y)*(p*q*r*t+b*t*q*y+a*b*z))==0
S=D.subs({a:0,p:0})
assert s.expand(S-b*t*q*y**2*(c-t*y))==0
assert F.subs(p,0).rank()==1 and H.subs(a,0).rank()==1
# Independent tensor expansion along all 27 coefficients.
X=s.symbols('T0:3');U=s.symbols('U0:3');V=s.symbols('V0:3')
central=p*q*r*X[0]*U[0]*V[0]+t*(p*X[0]*U[1]*V[1]+q*X[1]*U[0]*V[1]+r*X[1]*U[1]*V[0])+k*X[1]*U[1]*V[1]
private=X[2]*(a*U[0]-t*U[1])*V[1]+U[2]*(b*V[0]-t*V[1])*X[1]+V[2]*(c*X[0]-t*X[1])*U[1]
assert s.expand(sum(X[i]*U[j]*V[l]*W[j,l]for i,W in enumerate([F,G,H])for j,l in it.product(range(3),repeat=2))-central-private)==0
out=dict(determinant=str(D),single_aligned_degenerate=str(s.factor(S)),exact_tensor_coefficients=27)
print(out)
with Path('FMM-A1640-five-slot-two-common-uniform-pencil.json').open('x')as file:json.dump(out,file,indent=2)
