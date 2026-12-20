from pathlib import Path
H=Path('fmm_double_triplet_pencil_reciprocal_linear.py').read_text();i=H.index('# r_i=');exec(H[:i]);
from fmm_double_triplet_pencil_algebraic_util import *
u=omega;d=algebraic_domain(q);ext=sqrt(-3)
def f(z):return factor(d.to_sympy(expr_to_frac(z,d,q)),extension=ext)
p0=1+u-u*q;A=A.subs(p,p0);F=F.subs(p,p0);G=G.subs(p,p0);Dsk=Dsk.subs(p,p0);z0=z0.subs(p,p0);K=f(K.subs(p,p0));
M=matrix_to_dm(A,d,q);R,pi=M.rref(method='GJ');R=R.to_Matrix();rest=[j for j in range(6) if j not in pi];
N=Matrix.zeros(6,len(rest))
for j,k in enumerate(rest):
 N[k,j]=1
 for t,h in enumerate(pi):N[h,j]=f(-R[t,k])
print('piv',pi,'kernel',N,flush=True)
r=symbols('a:'+str(N.cols));V=N*Matrix(r)
J=[sum(V[(i+1)%3]*V[(i+2)%3]*F[i,k]-V[3+(i+1)%3]*V[3+(i+2)%3]*G[i,k] for i in range(3)) for k in range(3)];D1=Dsk.subs(dict(zip(v,V)));Z1=z0.subs(dict(zip(v,V)));D2=3*K*K*(prod(V[:3])-prod(V[3:]))-D1**2*Z1
P=[expr_to_poly(w,d,q,r) for w in [*J,D2,D1,Z1]]
for i,j in enumerate(P):print('eq',i,'coeffs',[(k,f(v)) for k,v in j.terms()],flush=True)
if len(r)==2:
 W=[expr_to_poly(w.as_expr().subs(r[0],1),d,q,[r[1]]) for w in P[:4]];print('gcd chart a0=1',gcd_list(W),flush=True);print('chart a0=0',[f(w.as_expr().subs({r[0]:0,r[1]:1})) for w in P[:4]],flush=True)
