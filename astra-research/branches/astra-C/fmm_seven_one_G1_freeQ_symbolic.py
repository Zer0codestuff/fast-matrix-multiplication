"""One-parameter exact commutation obstruction with arbitrary Q contexts."""
from pathlib import Path
from itertools import product,combinations
from sympy import Matrix,zeros,eye,Rational,symbols,Poly,QQ,factor,lcm
from sympy.polys.matrices import DomainMatrix
import argparse, json,random,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--chart',type=int,default=0)
P.add_argument('--certificate-source',default='C-FMM-290-G1-commutation-free-1_1.json')
a=P.parse_args()
ell=symbols('ell');K0=QQ.frac_field(ell)
Q=Rational
E=[zeros(3) for _ in range(9)]
for i,e in enumerate(E):e[i//3,i%3]=1
B=[E[0]+E[4],E[8],E[0]-E[4],E[1],E[3],E[2],E[5],E[6],E[7]]
U=Matrix.diag(Q(1,2),Q(-1,2));F=Matrix([[0,1],[Q(-3,4),0]])
r0=[(U*M[:2,:2]).trace() for M in B]
s0=[((F-2*U)*M[:2,:2]).trace() for M in B]
r0[5:7]=[1,ell] if a.chart==0 else [ell,1]
s0[5:7]=[-2*w for w in r0[5:7]]
u=Matrix(r0);v=Matrix(s0);w=-u-v
p=eye(9)[:,0];q=eye(9)[:,1];gamma=Q(2,3)
H=gamma*(u[2:,:]*v[2:,:].T+v[2:,:]*w[2:,:].T+w[2:,:]*u[2:,:].T)
A=Matrix([[(B[0]*b*c).trace() for c in B[2:]] for b in B[2:]])-H
def dmatrix(A):
    return DomainMatrix.from_Matrix(A).convert_to(K0)
_,J=dmatrix(A).rref();L=A[:,list(J)];_,I=dmatrix(L.T).rref();I=list(I)
K=L[I,:].inv()*A[I,:]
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
assert nv not in piv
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
        if not q.denom.is_ground:bads.append(q.denom.as_expr())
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
       hit=True;C0=[dict(eq=i,coeff=str(K0.to_sympy(c/h))) for i,c in w.items()]
       for c in w.values():
           cc=c/h
           if not cc.denom.is_ground:bads.append(cc.denom.as_expr())
       break
bad=1
for d in set(bads):bad=lcm(bad,d)
O=dict(chart=a.chart,affine=n,processed=t,pivots=len(H),unit=hit,bad_denominator=str(factor(bad)),certificate=C0,coordinates=dict(P_basis=I,Q_basis=J,free=fr))
Path(a.out).write_text(json.dumps(O,indent=2));print({k:v for k,v in O.items() if k!='certificate'},'cert',len(C0),flush=True)
