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
P.add_argument('--out',required=True);P.add_argument('--order',type=int,choices=(2,3),default=2);P.add_argument('--signs',default='1,1');P.add_argument('--eval');P.add_argument('--special',choices=('default','Dzero','bothzero'),default='default')
P.add_argument('--rref-method',default='CD');P.add_argument('--certificate-source',default='C-FMM-290-G1-commutation-free-1_1.json')
a=P.parse_args()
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
print('matrix A ready',flush=True)
AA=dmatrix(A);_,J=AA.rref(method=a.rref_method);LL=AA.extract(list(range(7)),list(J));_,I=LL.transpose().rref();I=list(I)
KK=LL.extract(I,list(range(4))).inv().matmul(AA.extract(I,list(range(7))))
assert LL.matmul(KK).sub(AA).is_zero_matrix and len(J)==len(I)==4
print('rank-four basis ready',flush=True)
REPS=[]
for h in product(range(9),repeat=3):
    if h==min(h,h[1:]+h[:1],h[2:]+h[:2]):REPS.append(h)
U0,V0,X0=[[native(h) for h in m] for m in (p+u,p+v,p+w)]
g0=native(gamma)
def unit(i):return [K0.one if j==i else K0.zero for j in range(9)]
PP=unit(0);QQ0=unit(1)
B0=[[K0.zero]*2+[b[i] for b in LL.to_list()] for i in range(4)]
C0=[[K0.zero]*2+c for c in KK.to_list()]
Y0=[unit(i) for i in (7,8)];X0b=[unit(i) for i in (5,6)]
fixed=[(g0,U0,V0,X0),(K0.one/3,QQ0,QQ0,QQ0)]+[(K0.one,PP,b,c) for b,c in zip(B0,C0)]
fixed.extend([(K0.one,QQ0,Y0[0],X0b[0]),(K0.one,[q+native(mu)*p for p,q in zip(PP,QQ0)],Y0[1],X0b[1])])
pairs=[(b,c) for b,c in product(B0,C0)]+[(b,c) for b,c in product(Y0,X0b)]
rows={}
for h,ijk in enumerate(REPS):
    i,j,k=ijk
    R={}
    co=native((B[i]*B[j]*B[k]).trace())
    for z,b,c,d in fixed:
        val=b[i]*c[j]*d[k]+b[j]*c[k]*d[i]+b[k]*c[i]*d[j]
        if val:co-=z*val
    for z,(b,c) in enumerate(pairs):
        for v1,v2,v3 in (ijk,ijk[1:]+ijk[:1],ijk[2:]+ijk[:2]):
            if v1<2 or not (b[v2] and c[v3]):continue
            u0=z*7+v1-2
            val=R.get(u0,K0.zero)+b[v2]*c[v3]
            if val:R[u0]=val
            else:R.pop(u0,None)
    if co:R[7*len(pairs)]=co
    if R:rows[h]=R
print('native affine expression built',flush=True)
W=DomainMatrix.from_rep(SDM(rows,(len(REPS),len(pairs)*7+1),K0))
nv=len(pairs)*7
Q1,piv=W.rref(method=a.rref_method)
S=Q1.to_list()
nv=len(pairs)*7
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
    O=dict(linear_inconsistent=True,unit=True,order=a.order,signs=a.signs,mu=str(mu),special=a.special,pivot_rank=len(piv)-1,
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
O=dict(order=a.order,signs=a.signs,mu=str(mu),special=a.special,affine=n,processed=t,pivots=len(H),unit=hit,bad_denominator=str(factor(bad)),certificate=C0,coordinates=dict(P_basis=I,Q_basis=J,free=fr))
Path(a.out).write_text(json.dumps(O,indent=2));print({k:v for k,v in O.items() if k!='certificate'},'cert',len(C0),flush=True)
