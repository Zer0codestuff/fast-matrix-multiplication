"""Audit intrinsic kernel polynomials of the singular constant at infinity."""
import collections,itertools,json
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A956-rational-curve-specializations-0.json'))
R=next(p for p in F['pole_tensors']if len(p['singular_constant'])==8);T=R['singular_constant']
M=[]
for k in range(3):
    A=sp.Matrix([t[k]for t in T]).applyfunc(sp.Rational)
    _,P=A.rref();M.append(A[:,list(P)])
V=[sum((sp.Rational(T[t][3])*M[0][t,i]*M[1][t,:].T*M[2][t,:]for t in range(8)),sp.zeros(5))for i in range(4)]
x=sp.symbols('x:4');S=sum((c*v for c,v in zip(x,V)),sp.zeros(5))
F0=[]
for k in range(3):
    P=[]
    for j in range(M[k].cols):
        a,b=[i for i in range(3)if i!=k]
        Q=sum((sp.Rational(T[t][3])*M[k][t,j]*M[a][t,:].T*M[b][t,:]for t in range(8)),
              sp.zeros(M[a].cols,M[b].cols))
        P.append(Q.reshape(1,Q.rows*Q.cols))
    F0.append(sp.Matrix.vstack(*P).rank())
assert F0==[4,5,5] and sp.expand(S.det())==0
v=sp.Matrix([-x[0]*x[2]+x[1]*x[3],0,0,-x[0]*x[2],x[0]*x[1]])
assert not any(map(sp.expand,S*v))
minor=None
for i,j in itertools.product(range(5),repeat=2):
    Q=S.minor_submatrix(i,j).det()
    if sp.expand(Q):minor=(i,j,sp.factor(Q));break
assert minor is not None
z=[sp.Poly(q,*x)for q in v];H=sorted(set.union(*(set(q.monoms())for q in z)))
span=sp.Matrix([[q.coeff_monomial(h)for h in H]for q in z]).rank();assert span==3
D=[]
for q in v:
    R=[sp.Poly(sp.diff(q,t),*x)for t in x];D.extend([[s.coeff_monomial(t)for s in R]for t in x])
assert sp.Matrix(D).rank()==4
assert sp.gcd_list(list(v)) in (1,-1)
out=dict(helpers=R['helpers']if isinstance(R,dict)else next(p['helpers']for p in F['pole_tensors']if len(p['singular_constant'])==8),
         intrinsic=F0,symbolic_matrix=S.tolist(),witness_4_minor=minor,right_kernel=list(v),
         kernel_span=span,essential_variable_dim=4,lower=7)
with Path('FMM-A959-exceptional-pole-kernel-obstruction.json').open('x')as file:
    json.dump(out,file,indent=2,default=str);file.write('\n')
print('verified pole singular constant: intrinsic 4x5x5, generic matrix rank 4, primitive kernel span 3, essential variables 4')
