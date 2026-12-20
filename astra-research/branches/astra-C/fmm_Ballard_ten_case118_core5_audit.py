"""Audit the two rank-five cores and final common-kernel obstructions."""
from pathlib import Path
from itertools import combinations
import sympy as s,json
x,y,z,t,a,b,c,p,q,mu,be=s.symbols('x y z t a b c p q mu be')
M=s.Matrix([[0,x,z,0,0,-c-x-z],[0,0,0,x,z,c],[0,y,b,0,0,0],[y-x,0,z-b,y,z,-x-z],[a-y,a,t,0,0,0],[y-x,0,0,y,t,-t-x]])
u=s.Matrix([0,0,0,1,0,1]);v=s.Matrix([[1,1,0,1,0,0]]);ell=s.Matrix([[1,1,-1,-1,0,0]])
assert ell*M==(x-y)*v
assert M.subs(a,y)[:,0]==(y-x)*u
assert M.subs(c,-x-z)*s.Matrix([0,0,0,1,1,1])==(y-x)*u
Y=M-(y-x)*u*v
KA=Y.subs(a,y)[[0,1,2,4,5],[1,2,3,4,5]]
KB=Y.subs(c,-x-z)[[0,1,2,4,5],[0,1,2,3,4]]
def factor(M):return s.factor(M.det(method='domain-ge'))
print('det A',factor(KA),'det B',factor(KB),flush=True)
AA=s.Matrix.vstack(*[KA.subs({c:-x-z+mu*(t-z),b:t+be*x,y:0}).diff(k) for k in (x,z,t)])
# Constant test for common right kernel at y=0. Seek a unit determinant in Q(mu,be), saturated mu ne 0.
solA=None
for ij in combinations(range(AA.rows),5):
 d=s.factor(AA[list(ij),:].det(method='domain-ge'))
 if d and s.simplify(d/mu).is_number and d!=0:solA=(ij,d);break
assert solA
# On x=0 of B, stacked transposes must have zero kernel for arbitrary linear a.
a0,a1,a2=s.symbols('a0 a1 a2')
BB=s.Matrix.vstack(*[KB.subs({x:0,a:a0*y+a1*z+a2*t,b:p*y+q*z}).diff(k).T for k in (y,z,t)])
solB=None
for ij in combinations(range(BB.rows),5):
 d=s.factor(BB[list(ij),:].det(method='domain-ge'))
 if d.is_number and d!=0:solB=(ij,d);break
assert solB
print('minor A',solA,'minor B',solB,flush=True)
Path('C-FMM-657-Ballard-case118-core5-audit.json').write_text(json.dumps({'det_A':str(factor(KA)),'det_B':str(factor(KB)),'minor_A':[list(solA[0]),str(solA[1])],'minor_B':[list(solB[0]),str(solB[1])]},indent=2))
