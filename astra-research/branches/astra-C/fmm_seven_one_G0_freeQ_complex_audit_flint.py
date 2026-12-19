"""Audit C291 by exact restricted affine solve, then replay commutator identity."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix,zeros,eye,Rational,symbols,QQ,factor,lcm,Poly,sqrt,fraction,cancel,simplify
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
import argparse, json,math,sys,functools
sys.set_int_max_str_digits(0)
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True)
a=P.parse_args()
ell0=symbols('ell');q=Rational;K=QQ.algebraic_field(sqrt(-3))
J0=json.loads(Path(a.source).read_text());uf=J0['uform']
assert J0['unit'];generic=J0['ell']=='ell';ell=ell0 if generic else q(J0['ell']);F=K.frac_field(ell0) if generic else K
e1,e2=(1,ell) if J0['chart']==0 else (ell,1)
# Numerical coordinate names: p,q,h,E12,E21,X1,X2,Y1,Y2.
def E(i,j):return eye(3)[:,i]*eye(3)[j,:]
B=[E(0,0)+E(1,1),E(2,2),E(0,0)-E(1,1),E(0,1),E(1,0),E(0,2),E(1,2),E(2,0),E(2,1)]
U=Matrix([0,0,0,int(uf=='lower'),int(uf=='upper'),e1,e2,0,0])
V=Matrix([0,0,sqrt(-3),-2*int(uf=='lower'),-2*int(uf=='upper'),-2*e1,-2*e2,0,0]);W=-U-V
ga=q(2,3)
pi=eye(9)[:,0];rho=eye(9)[:,1]
S=[pi+U,pi+V,pi+W]
T={(i,j,k):(B[i]*B[j]*B[k]).trace() for i,j,k in product(range(9),repeat=3)}
def cyc(co,p):
    return sum(co[0][p[i]]*co[1][p[(i+1)%3]]*co[2][p[(i+2)%3]] for i in range(3))
M=Matrix([[T[0,i,j]-ga*cyc(S,(0,i,j)) for j in range(2,9)] for i in range(2,9)])
I=J0['coordinates']['P_basis'];J=J0['coordinates']['Q_basis']
Lc=M[:,J];basis=Lc[I,:];Rc=basis.inv()*M[I,:]
@functools.lru_cache(maxsize=20000)
def native(e):
    if not generic:return K.from_sympy(e)
    u,v=fraction(cancel(e))
    p=F.field.ring.from_dict(Poly(u,ell0,domain=K).rep.to_dict())
    q=F.field.ring.from_dict(Poly(v,ell,domain=K).rep.to_dict())
    return F.field.new(p,q)
def D(A):
    return DomainMatrix.from_rep(DDM([[native(e) for e in r] for r in A.tolist()],A.shape,F)).to_sparse()
assert D(Lc*Rc-M).is_zero_matrix
P0=[zeros(2,1).col_join(Lc[:,i]) for i in range(4)]
P1=[zeros(2,1).col_join(Rc[i,:].T) for i in range(4)]
Q0=[eye(9)[:,i] for i in (7,8)]
Q1=[eye(9)[:,i] for i in (5,6)]
fixed=[(ga,S),(q(1,3),[rho]*3)]+[(1,[pi,P0[i],P1[i]]) for i in range(4)]+[(1,[rho,Q0[i],Q1[i]]) for i in range(2)]
var=[(f,g) for f,g in product(P0,P1)]+[(f,g) for f,g in product(Q0,Q1)]
coords=[(i,j,k) for i,j,k in product(range(9),repeat=3) if (i,j,k)<=min((j,k,i),(k,i,j))]
unit=eye(9)
Mat=Matrix([[cyc((unit[:,h],f,g),p) for f,g in var for h in range(2,9)] for p in coords])
R=Matrix([T[p]-sum(c*cyc(U,p) for c,U in fixed) for p in coords])
if J0.get('linear_inconsistent'):
    z=Matrix([[0]*(Mat.rows)])
    for c in J0['certificate']:
        z[0,c['row']]=__import__('sympy').sympify(c['coeff'])
    diff=D(z*Mat.row_join(R)-zeros(1,Mat.cols).row_join(Matrix([[1]])))
    assert all(simplify(F.to_sympy(k))==0 for row in diff.to_list() for k in row if k)
    O=dict(uform=uf,linear_inconsistent=True,identity_constant=1,identity_terms=len(J0['certificate']),pole_source=J0['bad_denominator'])
    Path(a.out).write_text(json.dumps(O,indent=2));print(O,flush=True)
    raise SystemExit(0)

from fmm_quadratic_rational_flint_field import K as FK, rref as frref, convert, show, fmpq_poly
D0=D(Mat.row_join(R)).to_sparse()
rr={}
for (i,j),v in D0.to_dok().items():
    rr.setdefault(i,{})[j]=convert(v)
print('matrix native sparse built',uf,len(rr),flush=True)
rows,piv,bad0,pr,delta=frref(rr,Mat.cols+1,track=True)
assert Mat.cols not in piv
fr=sorted(set(range(Mat.cols))-set(piv));assert fr==J0['coordinates']['free']
aff=[]
bad=[delta.a*delta.a+3*delta.b*delta.b,delta.d]
B0=convert(native(basis.det()));bad.extend([B0.a*B0.a+3*B0.b*B0.b,B0.d])
for j in range(Mat.cols):
    if j in fr:aff.append({1+fr.index(j):FK(1)})
    else:
        z=rows[piv.index(j)];r={0:z[Mat.cols]} if z.get(Mat.cols) else {}
        for k,f in enumerate(fr):
            if z.get(f):r[k+1]=-z[f]
        aff.append(r)
    for k in aff[-1].values():
        if k.d.degree()>0:bad.append(k.d)
MM=[[[aff[(4*i+j)*7+h] for j in range(4)] for i in range(4)] for h in range(7)]
H={}
def madd(x,y,coeff):
    for i,a0 in x.items():
        for j,b0 in y.items():
            w=tuple(sorted((i,j)));r=H.get(w,FK())+coeff*a0*b0
            if r:H[w]=r
            else:H.pop(w,None)
for Q0 in J0['certificate']:
    i,j,k,l=Q0['eq'];c=convert(native(__import__('sympy').sympify(Q0['coeff'])))
    if c.d.degree()>0:bad.append(c.d)
    A0=MM[i];B0=MM[j]
    for v in range(4):
        madd(A0[k][v],B0[v][l],c);madd(B0[k][v],A0[v][l],-c)
assert H=={(0,0):FK(1)}
badp=fmpq_poly([1])
for b in bad:
    if b and b.degree()>0:
        b=b/b.leading_coefficient()
        badp=badp*(b//badp.gcd(b))
Dp=Poly(show(badp,ell0),ell0,domain='QQ').sqf_part()
roots=__import__('sympy').solve(Dp.as_expr(),ell0)
out=dict(uform=uf,minor=str(factor(delta.expr(ell0,sqrt(-3)))),identity_terms=len(J0['certificate']),
         identity_constant=1,bad_squarefree=str(factor(Dp.as_expr())),exceptional_roots=list(map(str,roots)),
         pivot_rows=pr,pivot_cols=piv)
Path(a.out).write_text(json.dumps(out,indent=2));print({k:v for k,v in out.items() if not k.startswith('pivot')},flush=True)
