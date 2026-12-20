from pathlib import Path
H=Path('fmm_double_triplet_pencil_reciprocal_linear.py').read_text();i=H.index('# r_i=');exec(H[:i]);
from fmm_double_triplet_pencil_algebraic_util import *
b=symbols('b');d=1+omega;D=algebraic_domain(b)
def f(z):return D.to_sympy(expr_to_frac(z,D,b))
y3=f(-(d-b)/((d+1)*(1-b)));x3=f(y3+1);y1,y2=symbols('a c');x1=y2-1/d;x2=y1-d
sub1={a0:1,b0:b,c0:1,d0:d};sub2=dict(zip(v,[x1,x2,x3,y1,y2,y3]));
rad=expand((Dsk*tau-K*S0).subs(sub1).subs(sub2));meanZ=y1+d*y2-(d+1)*x3
U,_=linear_eq_to_matrix([rad,meanZ],[y1,y2]);print('det system',f(U.det()),flush=True);S=solve([rad,meanZ],[y1,y2]);
V=[f(z.subs(S)) for z in [x1,x2,x3,y1,y2,y3]];print('weights',V,flush=True)
F0=F.subs(sub1);G0=G.subs(sub1);M=[f(sum(V[(i+1)%3]*V[(i+2)%3]*F0[i,k]-V[3+(i+1)%3]*V[3+(i+2)%3]*G0[i,k] for i in range(3))) for k in range(3)]
D1=f(Dsk.subs(sub1).subs(dict(zip(v,V))));Z1=f(z0.subs(sub1).subs(dict(zip(v,V))));K1=f(K.subs(sub1));P1=f(prod(V[:3])-prod(V[3:]));print('mean',list(map(factor,M)),flush=True);print('Gram defect',factor(f(3*K1*K1*P1-D1*D1*Z1)),flush=True)
for z in [*M,3*K1*K1*P1-D1*D1*Z1]:
 zz=cancel(z,extension=sqrt(-3));print('numerator',zz.as_numer_denom()[0],flush=True)
