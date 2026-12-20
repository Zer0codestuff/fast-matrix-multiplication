from sympy import *
from sympy.polys.matrices import DomainMatrix
Q7=QQ.algebraic_field(sqrt(-3));omega=(-1+sqrt(-3))/2

def algebraic_domain(var):
 return Q7.frac_field(var)

def expr_to_frac(z,d,var):
 z=cancel(z,extension=sqrt(-3));N,D=z.as_numer_denom();N=Poly(N,var,extension=sqrt(-3));D=Poly(D,var,extension=sqrt(-3));r=d.field.ring
 return d.field.new(r.from_dict(N.rep.to_dict()),r.from_dict(D.rep.to_dict()))

def expr_to_poly(z,d,var,mons):
 M=Poly(z,*mons,domain='EX');V={t:expr_to_frac(v,d,var) for t,v in M.terms()}
 return Poly.from_dict(V,list(mons),domain=d)

def matrix_to_dm(A,d,var):
 return DomainMatrix.from_list_sympy(*A.shape,A.tolist()) if d is None else DomainMatrix([[expr_to_frac(z,d,var) for z in v] for v in A.tolist()],A.shape,d)
