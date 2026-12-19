"""Complex case: exactly one nonzero Q-P coefficient, normalized finite one-parameter charts."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix,zeros,eye,Rational,symbols,Poly,QQ,factor,lcm,sqrt,simplify
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
from sympy import fraction,cancel
import argparse, json,random,math,sys,functools
sys.set_int_max_str_digits(0)
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True)
P.add_argument('--rref-method',default='CD');P.add_argument('--certificate-source',default='C-FMM-290-G1-commutation-free-1_1.json')
a=P.parse_args()
J0=json.loads(Path(a.source).read_text()); assert J0['unit']
a.order=J0['order'];a.signs=J0['signs'];a.eval=None if J0['mu']=='mu' else J0['mu'];a.special=J0['special']
mu_var=symbols('mu')
mu=mu_var if a.eval is None else __import__('sympy').sympify(a.eval,locals={'s':sqrt(-3)})
alg=sqrt(-3);A0=QQ.algebraic_field(alg)
K0=A0.frac_field(mu_var) if a.eval is None else A0
generic=a.eval is None
Q=Rational
gamma=Q(2,3)
g1,g2=map(int,a.signs.split(','))
assert all(v in (-1,1) for v in (g1,g2)) and mu not in (0,-1)
E=[zeros(3) for _ in range(9)]
for i,e in enumerate(E):e[i//3,i%3]=1
B=[E[0]+E[4],E[8],E[0]-E[4],E[1],E[3],E[2],E[5],E[6],E[7]]
f=Matrix([[-1,-1]]);g=Matrix([[2,-1]]) if a.order==2 else Matrix([[-1,2]])
G=f.col_join(g)
c=alg*(g1*f+g2*g)/6
A=f;A2=(mu/(gamma*(mu+1)*G.det()))*g
Ni=Matrix([[-1,-1],[2,-1]])/(3*gamma)
Hr=Ni+A.T*A2/mu-A2.T*A
Gram=(G.inv().T*Hr*G.inv()).applyfunc(simplify)
de=simplify(Gram[0,1]+Q(g1*g2,6))
if a.special=='default':d,e=1,de
else:
    assert de==0
    d,e=(0,1) if a.special=='Dzero' else (0,0)
U=Matrix([[c[0],d*f[0]],[e*g[0],-c[0]]])
V=Matrix([[c[1],d*f[1]],[e*g[1],-c[1]]])
r0=[(U*M[:2,:2]).trace() for M in B]
s0=[(V*M[:2,:2]).trace() for M in B]
r0[6]=A[0];s0[6]=A[1];r0[8]=A2[0];s0[8]=A2[1]
u=Matrix(r0);v=Matrix(s0);w=-u-v
p=eye(9)[:,0];q=eye(9)[:,1]
H=gamma*(u[2:,:]*v[2:,:].T+v[2:,:]*w[2:,:].T+w[2:,:]*u[2:,:].T)
A=Matrix([[(B[0]*b*c).trace() for c in B[2:]] for b in B[2:]])-H
A[6,4]-=mu
@functools.lru_cache(maxsize=20000)
def native(e):
    if not generic:return A0.from_sympy(e)
    u,v=fraction(cancel(e))
    p=K0.field.ring.from_dict(Poly(u,mu_var,domain=A0).rep.to_dict())
    q=K0.field.ring.from_dict(Poly(v,mu_var,domain=A0).rep.to_dict())
    return K0.field.new(p,q)
def exactsym(q):
    if not generic:return K0.to_sympy(q)
    h=q.denom.LC
    u=q.numer.quo_ground(h).as_expr()
    v=q.denom.quo_ground(h).as_expr()
    return cancel(u/v,extension=sqrt(-3))
def den(q):
    return q.denom.monic().as_expr()
def dmatrix(A):
    return DomainMatrix.from_rep(DDM([[native(e) for e in r] for r in A.tolist()],A.shape,K0)).to_sparse()
from sympy.polys.matrices.sdm import SDM
from collections import defaultdict
from fmm_quadratic_rational_flint_field import K as FK, rref as frref, convert, show, fmpq_poly
I=J0['coordinates']['P_basis'];J=J0['coordinates']['Q_basis']
LL=dmatrix(A[:,J]);DD=LL.extract(I,list(range(4)));KK=DD.inv().matmul(dmatrix(A[I,:]))
assert LL.matmul(KK).sub(dmatrix(A)).is_zero_matrix
P0=[[FK(),FK()]+[convert(LL.to_list()[h][i]) for h in range(7)] for i in range(4)]
P1=[[FK(),FK()]+[convert(v) for v in row] for row in KK.to_list()]
E0=[[FK(int(j==i)) for j in range(9)] for i in range(9)]
UU,VV,WW=[[convert(native(g)) for g in f] for f in (p+u,p+v,p+w)]
rho=E0[1];pi=E0[0];mu0=convert(native(mu))
target={(i,j,k):FK(int((B[i]*B[j]*B[k]).trace())) for i,j,k in product(range(9),repeat=3)}
coords=[(i,j,k) for i,j,k in product(range(9),repeat=3) if (i,j,k)<= min((j,k,i),(k,i,j))]
def evalcyc(co,t):
    return sum((co[0][t[i]]*co[1][t[(i+1)%3]]*co[2][t[(i+2)%3]] for i in range(3)),FK())
fixed=[(convert(native(gamma)),[UU,VV,WW]),(FK(1)/3,[rho,rho,rho])]
fixed.extend((FK(1),[pi,b,c]) for b,c in zip(P0,P1))
fixed.extend(((FK(1),[rho,E0[7],E0[5]]),(FK(1),[[q+mu0*p for p,q in zip(pi,rho)],E0[8],E0[6]])))
var=[[E0[i],b,c] for b,c in list(product(P0,P1))+list(product(E0[7:9],E0[5:7])) for i in range(2,9)]
nv=len(var)
rows={}
for h,t in enumerate(coords):
    L={}
    for j,f in enumerate(var):
        if z:=evalcyc(f,t):L[j]=z
    z=target[t]-sum((v*evalcyc(f,t) for v,f in fixed),FK())
    if z:L[nv]=z
    if L:rows[h]=L
if J0.get('linear_inconsistent'):
    LL=[FK() for _ in range(nv+1)]
    for q0 in J0['certificate']:
        c=convert(native(__import__('sympy').sympify(q0['coeff'])))
        for j,w in rows[q0['row']].items():LL[j]+=c*w
    assert LL==[FK()]*nv+[FK(1)]
    O=dict(linear_inconsistent=True,identity_constant=1,identity_terms=len(J0['certificate']),mu=str(mu),order=a.order,signs=a.signs,special=a.special)
else:
    if 'pivot_rows'in J0:
        local={i:rows[j] for i,j in enumerate(J0['pivot_rows'])}
    else:local=rows
    Q0,piv,ps,ii,det0=frref(local,nv+1,track=True)
    assert nv not in piv
    free=sorted(set(range(nv))-set(piv))
    if 'pivot_cols'in J0:assert list(piv)==J0['pivot_cols'] and free==J0['coordinates']['free']
    AFF=[];bads=[det0.a*det0.a+3*det0.b*det0.b,det0.d]
    D0=convert(DD.det());bads.extend([D0.a*D0.a+3*D0.b*D0.b,D0.d])
    for j in range(nv):
        if j in free:R={free.index(j)+1:FK(1)}
        else:
            w=Q0[piv.index(j)]
            R={0:w[nv]} if w.get(nv) else {}
            for h,k in enumerate(free):
                if w.get(k):R[h+1]=-w[k]
        AFF.append(R)
        for q in R.values():
            if q.d.degree()>0:bads.append(q.d)
    Z=[[[AFF[(i*4+j)*7+h] for j in range(4)] for i in range(4)] for h in range(7)]
    S={}
    def add(x,y,z):
        for i,v in x.items():
            for j,w in y.items():
                k=tuple(sorted((i,j)));r=S.get(k,FK())+z*v*w
                if r:S[k]=r
                else:S.pop(k,None)
    for f in J0['certificate']:
        i,j,k,l=f['eq'];u=convert(native(__import__('sympy').sympify(f['coeff'])))
        if 'monomial'in f:assert not any(f['monomial'])
        if u.d.degree()>0:bads.append(u.d)
        for h in range(4):
            add(Z[i][k][h],Z[j][h][l],u)
            add(Z[j][k][h],Z[i][h][l],-u)
    assert S=={(0,0):FK(1)}
    bad=fmpq_poly([1])
    for b in bads:
        if b and b.degree()>0:
            b=b/b.leading_coefficient();bad=bad*(b//bad.gcd(b))
    B0=Poly(show(bad,mu_var),mu_var,domain='QQ').sqf_part()
    O=dict(identity_constant=1,identity_terms=len(J0['certificate']),mu=str(mu),
           order=a.order,signs=a.signs,special=a.special,bad_squarefree=str(factor(B0.as_expr())),
           minor=str(factor(det0.expr(mu_var,alg))),matrix_chart=J0['coordinates'])
Path(a.out).write_text(json.dumps(O,indent=2));print({k:v for k,v in O.items() if k!='matrix_chart'},flush=True)
