"""Audit C291 by exact restricted affine solve, then replay commutator identity."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix,zeros,eye,Rational,symbols,QQ,factor,lcm,Poly,sqrt,fraction,cancel,simplify
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
from sympy.polys.fields import FracElement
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
nv=Mat.cols;free=J0['coordinates']['free'];pivot=sorted(set(range(nv))-set(free))
assert len(pivot)==103 and nv==140
_,Prows=D(Mat[:,pivot].subs(ell0,1) if generic else Mat[:,pivot]).transpose().rref();Prows=list(Prows);assert len(Prows)==103
print('selected pivot rows',uf,len(Prows),flush=True)
def primitive(q):
    if not q:return q
    v=q.denom.LC
    if not v.is_one:
        return FracElement(q.field,q.numer.quo_ground(v),q.denom.quo_ground(v))
    return q
def sparse_det(M):
    rows=[dict(r) for r in M.to_list()] if False else [dict((j,z) for j,z in enumerate(r) if z) for r in M.to_list()]
    co=[set(i for i,r in enumerate(rows) if j in r) for j in range(len(rows))]
    delta=F.one;swaps=0;n=len(rows);R=[];C=[];witness=[]
    for q in range(n):
        best=None
        for i,x in enumerate(rows):
            for j,h in x.items():
                k=((len(x)-1)*(len(co[j])-1), h.numer.total_degree()+h.denom.total_degree(),len(x)+len(co[j]),i,j)
                if best is None or k<best:best=k
        assert best
        i,j=best[-2:];pivot=rows[i][j];delta=primitive(delta*pivot);R.append(i);C.append(j)
        witness.append(str(F.to_sympy(primitive(pivot))))
        E={s:primitive(v/pivot) for s,v in rows[i].items() if s!=j}
        for s in rows[i]:co[s].discard(i)
        rows[i]={}
        for k in list(co[j]):
            coef=rows[k].pop(j)
            for s,e in E.items():
                old=rows[k].get(s,F.zero)
                z=primitive(old-coef*e)
                if z:rows[k][s]=z;co[s].add(k)
                else:rows[k].pop(s,None);co[s].discard(k)
        co[j]=set()
    for P0 in (R,C):
        swaps+=sum(P0[i]>P0[j] for i,j in combinations(range(n),2))
    return (delta if swaps%2==0 else -delta),witness
D0,det_certificate=sparse_det(D(Mat[Prows,pivot])) if generic else (D(Mat[Prows,pivot]).det(),[])

assert D0!=F.zero
print('leading minor',factor(F.to_sympy(D0)),flush=True)
Restr=D(Mat[Prows,:].row_join(R[Prows,:])).to_sparse()
UFF,piv=Restr.rref();assert list(piv)==pivot
A=UFF.to_list();aff=[]
bad=[D0.numer.monic().as_expr(),D0.denom.monic().as_expr(),basis.det()] if generic else []
for j in range(nv):
    if j in free:aff.append({1+free.index(j):F.one})
    else:
        z=A[pivot.index(j)];r={0:z[nv]} if z[nv] else {}
        for k,f in enumerate(free):
            if z[f]:r[k+1]=-z[f]
        aff.append(r)
    for k in aff[-1].values():
        if generic and not k.denom.is_ground:bad.append(k.denom.monic().as_expr())
MM=[[[aff[(4*i+j)*7+h] for j in range(4)] for i in range(4)] for h in range(7)]
H={}
def madd(x,y,coeff):
    for i,a0 in x.items():
        for j,b0 in y.items():
            w=tuple(sorted((i,j)));r=H.get(w,F.zero)+coeff*a0*b0
            if r:H[w]=r
            else:H.pop(w,None)
for Q0 in J0['certificate']:
    i,j,k,l=Q0['eq'];c=native(__import__('sympy').sympify(Q0['coeff']))
    if generic and not c.denom.is_ground:bad.append(c.denom.monic().as_expr())
    A0=MM[i];B0=MM[j]
    for v in range(4):
        madd(A0[k][v],B0[v][l],c);madd(B0[k][v],A0[v][l],-c)
assert all(simplify(F.to_sympy(c-(F.one if k==(0,0) else F.zero)))==0 for k,c in H.items()) and (0,0) in H
Dp=Poly(1,ell0,domain=K)
for z in bad:
    n,d=__import__('sympy').fraction(__import__('sympy').cancel(z))
    for u in (n,d):
        v=Poly(u,ell0,domain=K)
        assert not v.is_zero
        Dp=Dp.lcm(v.sqf_part())
roots=__import__('sympy').solve(Dp.as_expr(),ell0)
O=dict(uform=uf,rank_four_basis=[I,list(J)],pivot_columns=pivot,pivot_rows=Prows,determinant_pivots=det_certificate,minor=str(factor(F.to_sympy(D0))),
       identity_terms=len(J0['certificate']),identity_constant=1,bad_squarefree=str(factor(Dp.as_expr())),exceptional_roots=list(map(str,roots)))
Path(a.out).write_text(json.dumps(O,indent=2));print({k:v for k,v in O.items() if not k.startswith('pivot')},flush=True)
