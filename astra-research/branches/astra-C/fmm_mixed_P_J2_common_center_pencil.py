"""Exact raw common-center pencil with v(r) normalized to 1."""
import sympy as S
delta=S.sqrt(-3); om=(-1+delta)/2; om2=(-1-delta)/2
z,t=S.symbols('z t')
u=-z**2/(z**3+1); w=-z/(z**3+1); tau=(z**3-1)/(2*delta*(z**3+1))
U,W,V,P=map(S.Matrix,[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]])
Q=-2*delta*w*U+2*delta*u*W+2*tau*V
F=(P+Q)/2;G=(P-Q)/2
L=[-V/2+U+W,-V/2+om*U+om2*W,-V/2+om2*U+om*W]
rr=S.Matrix([u,w,1,0])
H=S.zeros(4)
for i in range(3):
 H+=2*(1+t*L[i].dot(rr))/3*L[(i+2)%3]*L[(i+1)%3].T
H+=(1+t*F.dot(rr))*V*G.T+(1+t*V.dot(rr))*G*F.T+(1+t*G.dot(rr))*F*V.T
H=H.applyfunc(S.cancel)
det=S.Poly(H.det(method='berkowitz'),t)
res=sum(S.factor(S.cancel(co))*t**mon[0] for mon,co in det.terms())
expect=2-38*tau**2 + 13*t*tau**2 +(3+9*tau**2)*t*tau**2-21*t*t*tau**4 # replaced with exact expression below
tt=S.symbols('tau')
s2=S.symbols('s')
zz=S.symbols('zz')
num,den=S.fraction(S.factor(res))
n=S.Poly(num,z)
z3=sum(co*zz**(mon[0]//3) for mon,co in n.terms())
assert all(mon[0]%3==0 for mon,_ in n.terms())
simple=S.factor((z3/(48*(zz+1)**4)).subs(zz,(1+s2)/(1-s2)).subs(s2,2*delta*tt))
print('det in tau:', simple)
