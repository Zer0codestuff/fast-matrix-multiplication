from pathlib import Path
H=Path('fmm_double_triplet_pencil_reciprocal_linear.py').read_text();i=H.index('# r_i=');exec(H[:i]);
from fmm_double_triplet_pencil_algebraic_util import *
u=omega;d=algebraic_domain(q)
def norm(z):return d.to_sympy(expr_to_frac(z,d,q))
p0=1+u-u*q;A=A.subs(p,p0);F=F.subs(p,p0);G=G.subs(p,p0);Dsk=Dsk.subs(p,p0);z0=z0.subs(p,p0);K=norm(K.subs(p,p0))
N=matrix_to_dm(A,d,q).nullspace().to_Matrix().T;print('kernel',N,flush=True)
if not N.cols:raise SystemExit()
r=symbols('a:'+str(N.cols));V=N*Matrix(r)
J=[sum(V[(i+1)%3]*V[(i+2)%3]*F[i,k]-V[3+(i+1)%3]*V[3+(i+2)%3]*G[i,k] for i in range(3)) for k in range(3)];
D1=Dsk.subs(dict(zip(v,V)));Z1=z0.subs(dict(zip(v,V)));D2=3*K*K*(prod(V[:3])-prod(V[3:]))-D1**2*Z1
P=[expr_to_poly(w,d,q,r).as_expr() for w in [*J,D2,D1,Z1]]
print('equations',P,flush=True)
if len(r)==2:
 W=[expr_to_poly(w.subs(r[0],1),d,q,[r[1]]) for w in P[:4]];print('gcd chart a0=1',gcd_list(W),flush=True);print('chart a0=0',[norm(w.subs({r[0]:0,r[1]:1})) for w in P[:4]],flush=True)
