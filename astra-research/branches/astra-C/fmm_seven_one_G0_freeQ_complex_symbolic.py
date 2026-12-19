"""Complex one-sided g=0 family; any Q auxiliary pair allowed."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix,zeros,eye,Rational,symbols,Poly,QQ,factor,lcm,sqrt,simplify
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.ddm import DDM
from sympy import fraction,cancel
import argparse, json,random,math,sys,functools
sys.set_int_max_str_digits(0)
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--chart',type=int,default=0);P.add_argument('--uform',choices=('zero','upper','lower'),default='zero');P.add_argument('--eval')
P.add_argument('--certificate-source',default='C-FMM-290-G1-commutation-free-1_1.json')
a=P.parse_args()
ell0=symbols('ell');ell=ell0 if a.eval is None else Rational(a.eval);A0=QQ.algebraic_field(sqrt(-3));generic=a.eval is None;K0=A0.frac_field(ell0) if generic else A0
Q=Rational
E=[zeros(3) for _ in range(9)]
for i,e in enumerate(E):e[i//3,i%3]=1
B=[E[0]+E[4],E[8],E[0]-E[4],E[1],E[3],E[2],E[5],E[6],E[7]]
U=Matrix([[0,int(a.uform=='upper')],[int(a.uform=='lower'),0]]);F=Matrix.diag(sqrt(-3)/2,-sqrt(-3)/2)
r0=[(U*M[:2,:2]).trace() for M in B]
s0=[((F-2*U)*M[:2,:2]).trace() for M in B]
r0[5:7]=[1,ell] if a.chart==0 else [ell,1]
s0[5:7]=[-2*w for w in r0[5:7]]
u=Matrix(r0);v=Matrix(s0);w=-u-v
p=eye(9)[:,0];q=eye(9)[:,1];gamma=Q(2,3)
H=gamma*(u[2:,:]*v[2:,:].T+v[2:,:]*w[2:,:].T+w[2:,:]*u[2:,:].T)
A=Matrix([[(B[0]*b*c).trace() for c in B[2:]] for b in B[2:]])-H
@functools.lru_cache(maxsize=20000)
def native(e):
    if not generic:return A0.from_sympy(e)
    u,v=fraction(cancel(e))
    p=K0.field.ring.from_dict(Poly(u,ell0,domain=A0).rep.to_dict())
    q=K0.field.ring.from_dict(Poly(v,ell0,domain=A0).rep.to_dict())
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
_,J=dmatrix(A).rref();L=A[:,list(J)];_,I=dmatrix(L.T).rref();I=list(I)
K=dmatrix(L[I,:]).inv().matmul(dmatrix(A[I,:])).to_Matrix()
assert dmatrix(L*K-A).is_zero_matrix and len(J)==len(I)==4
REPS=[]
for E0 in product(range(9),repeat=3):
    if E0==min(E0,E0[1:]+E0[:1],E0[2:]+E0[:2]):REPS.append(E0)
def cyc(a,b,c):
 return Matrix([a[i]*b[j]*c[k]+a[j]*b[k]*c[i]+a[k]*b[i]*c[j] for i,j,k in REPS])
F0=Matrix([(B[i]*B[j]*B[k]).trace() for i,j,k in REPS])-cyc(q,q,q)/3-gamma*cyc(p+u,p+v,p+w)
EPS=[]
def addblock(b,c):
    EPS.extend(cyc(eye(9)[:,i],b,c) for i in range(2,9))
for i in range(4):
    b=zeros(2,1).col_join(L[:,i]);c=zeros(2,1).col_join(K[i,:].T)
    F0-=cyc(p,b,c)
    for j in range(4):
        addblock(b,zeros(2,1).col_join(K[j,:].T))
for r in range(2):
    b=eye(9)[:,7+r];c=eye(9)[:,5+r]
    F0-=cyc(q,b,c)
    for j in range(2):addblock(b,eye(9)[:,5+j])
W=dmatrix(Matrix.hstack(*EPS,F0)).to_sparse()
Q1,piv=W.rref()
S=Q1.to_list()
nv=len(EPS)
if nv in piv:
    E=[K0.zero]*nv+[K0.one]
    RR=DomainMatrix.from_rep(DDM([[j] for j in E],(nv+1,1),K0)).to_sparse()
    C0,pr=W.transpose().hstack(RR).rref()
    assert len(W.to_list()) not in pr
    q=C0.to_list();v0=[K0.zero]*W.shape[0]
    for i,k in enumerate(pr):v0[k]=q[i][-1]
    HH=DomainMatrix.from_rep(DDM([[j] for j in v0],(len(v0),1),K0)).to_sparse()
    Delta=W.transpose().matmul(HH).sub(RR)
    if not Delta.is_zero_matrix:
        dif=[K0.to_sympy(row[0]) for row in Delta.to_list() if row[0]]
        print('DEBUG mismatch',len(dif),dif[:4],flush=True)
        assert all(simplify(q)==0 for q in dif)
    bad=1
    if generic:
      for j in v0:
        if j:bad=lcm(bad,den(j))
      for e in K:
        q=native(e)
        if q:bad=lcm(bad,den(q))
    O=dict(linear_inconsistent=True,unit=True,uform=a.uform,ell=str(ell),chart=a.chart,pivot_rank=len(piv)-1,
           bad_denominator=str(factor(bad)),coordinates=dict(P_basis=I,Q_basis=J),
           certificate=[dict(row=i,coeff=str(exactsym(j))) for i,j in enumerate(v0) if j])
    Path(a.out).write_text(json.dumps(O,indent=2));print({k:v for k,v in O.items() if k!='certificate'},
        'cert',len(O['certificate']),flush=True)
    raise SystemExit(0)
fr=sorted(set(range(nv))-set(piv));n=len(fr)
print('affine',n,'pivot',len(piv),'rank4 chart',I,J,flush=True)
aff=[]
bads=[]
for q0 in range(nv):
    if q0 in fr:aff.append({1+fr.index(q0):K0.one})
    else:
        R=S[piv.index(q0)];d={0:R[nv]} if R[nv] else {}
        for j,k in enumerate(fr):
            if R[k]:d[1+j]=-R[k]
        aff.append(d)
    for q in aff[-1].values():
        if generic and not q.denom.is_ground:bads.append(den(q))
Z=(0,0)
def muladd(S,A,B,sgn=1):
    for e,x in A.items():
        for f,y in B.items():
            w=tuple(sorted((e,f)));z=S.get(w,K0.zero)+sgn*x*y
            if z:S[w]=z
            else:S.pop(w,None)
Mats=[[[aff[(4*i+j)*7+z] for j in range(4)] for i in range(4)] for z in range(7)]
def eq(a,b,i,k):
    A=Mats[a];B=Mats[b];r={}
    for j in range(4):
      muladd(r,A[i][j],B[j][k]);muladd(r,B[i][j],A[j][k],-1)
    return r
def reduce(R,Q,PP):
    p={}
    while R:
        k=max(R)
        if k not in Q:p[k]=R.pop(k);continue
        z=R[k];q,w=Q[k]
        for j,x in q.items():
            f=R.get(j,K0.zero)-z*x
            if f:R[j]=f
            else:R.pop(j,None)
        for j,x in w.items():
            f=PP.get(j,K0.zero)-z*x
            if f:PP[j]=f
            else:PP.pop(j,None)
    return p,PP
sel=[]
if Path(a.certificate_source).exists():
     sel=[tuple(c['eq']) for c in json.loads(Path(a.certificate_source).read_text())['certificate']]
sel+= [tuple(z) for i,j in combinations(range(7),2) for z in product((i,),(j,),range(4),range(4))]
sel=list(dict.fromkeys(sel))
H={};hit=False;t=0;C0=[]
for z in sel:
    r=eq(*z)
    if not r:continue
    q,w=reduce(r,H,{z:K0.one});t+=1
    if not q:continue
    k=max(q);h=q[k];H[k]=({m:c/h for m,c in q.items()},{j:c/h for j,c in w.items()})
    if t%25==0:print('processed',t,'pivots',len(H),flush=True)
    if k==Z:
       hit=True;C0=[dict(eq=i,coeff=str(exactsym(c/h))) for i,c in w.items()]
       for c in w.values():
           cc=c/h
           if generic and not cc.denom.is_ground:bads.append(den(cc))
       break
bad=1
for d in set(bads):bad=lcm(bad,d)
O=dict(chart=a.chart,uform=a.uform,ell=str(ell),affine=n,processed=t,pivots=len(H),unit=hit,bad_denominator=str(factor(bad)),certificate=C0,coordinates=dict(P_basis=I,Q_basis=J,free=fr))
Path(a.out).write_text(json.dumps(O,indent=2));print({k:v for k,v in O.items() if k!='certificate'},'cert',len(C0),flush=True)
