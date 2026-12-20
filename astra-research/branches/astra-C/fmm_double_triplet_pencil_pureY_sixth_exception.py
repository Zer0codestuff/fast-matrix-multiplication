from pathlib import Path
H=Path('fmm_double_triplet_pencil_reciprocal_linear.py').read_text();i=H.index('# r_i=');exec(H[:i]);
from fmm_double_triplet_pencil_algebraic_util import *
b=symbols('b');D=algebraic_domain(b)
for z in [1+omega,-omega]:
 M=A.subs({a0:1,c0:1,d0:z});N=matrix_to_dm(M,D,b).nullspace().to_Matrix().T;print('D',z,'kernel',N,flush=True)
 r=symbols('r:'+str(N.cols));U=N*Matrix(r);hzz=expr_to_poly(z0.subs({a0:1,c0:1,d0:z}).subs(dict(zip(v,U))),D,b,r);print('HZZ',hzz.as_expr(),flush=True)
