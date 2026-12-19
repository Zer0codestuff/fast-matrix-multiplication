"""Exact affine pencil + quadratic commutator system at rational relative gauges."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from fractions import Fraction
from sympy import Matrix,zeros,eye,Rational,symbols,Poly
import argparse, json,random,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--gauge',default='1,0,0,1');P.add_argument('--ell',default='1,1');P.add_argument('--free-Q',action='store_true')
P.add_argument('--max-degree',type=int,default=3);P.add_argument('--max-multiply',type=int,default=25000)
a=P.parse_args()
Q=Rational
E=[zeros(3) for _ in range(9)]
for i,e in enumerate(E):e[i//3,i%3]=1
B=[E[0]+E[4],E[8],E[0]-E[4],E[1],E[3],E[2],E[5],E[6],E[7]]
G=Matrix(2,2,list(map(Q,a.gauge.split(','))))
U=G*Matrix.diag(Q(1,2),Q(-1,2))*G.inv()
F=G*Matrix([[0,1],[Q(-3,4),0]])*G.inv()
r0=[(U*M[:2,:2]).trace() for M in B]
s0=[((F-2*U)*M[:2,:2]).trace() for M in B]
r0[5:7]=[Q(w) for w in a.ell.split(',')];s0[5:7]=[-2*w for w in r0[5:7]]
u=Matrix(r0);v=Matrix(s0);w=-u-v
p=eye(9)[:,0];q=eye(9)[:,1];gamma=Q(2,3)
H=gamma*(u[2:,:]*v[2:,:].T+v[2:,:]*w[2:,:].T+w[2:,:]*u[2:,:].T)
A=Matrix([[(B[0]*b*c).trace() for c in B[2:]] for b in B[2:]])-H
J=list(A.rref()[1]);L=A[:,J];I=list(L.T.rref()[1]);K=L[I,:].inv()*A[I,:]
assert L*K==A and len(J)==len(I)==4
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
    for j in (range(2) if a.free_Q else [r]):addblock(b,eye(9)[:,5+j])
W=Matrix.hstack(*EPS)
y,free=W.gauss_jordan_solve(F0)
assert W*y==F0
x=list(free);n=len(x);Z=(0,)*n;U0=[tuple(int(i==j) for i in range(n)) for j in range(n)]
Mat=[]
for j in range(7):
    EE=Matrix(4,4,[y[i*7+j] for i in range(16)])
    D=[[(dict((m,Fraction(c)) for m,c in Poly(EE[i,k],*x,domain='QQ').terms() if c)) for k in range(4)] for i in range(4)]
    Mat.append(D)
def muladd(S,A,B,sgn=1):
    for e,x in A.items():
        for f,y in B.items():
            w=tuple(a+b for a,b in zip(e,f));z=S.get(w,0)+sgn*x*y
            if z:S[w]=z
            else:S.pop(w,None)
E0=[];indices=[]
for (a1,A),(b1,B) in combinations(enumerate(Mat),2):
    for i,k in product(range(4),repeat=2):
        r={}
        for j in range(4):
            muladd(r,A[i][j],B[j][k]);muladd(r,B[i][j],A[j][k],-1)
        if r:E0.append(r);indices.append([a1,b1,i,k])
print('affine dim',n,'equations',len(E0),flush=True)
def monom(e):return (sum(e),e)
def reduce(R,Q,PP):
    p={}
    while R:
        k=max(R,key=monom)
        if k not in Q:p[k]=R.pop(k);continue
        z=R[k];q,w=Q[k]
        for j,x in q.items():
            f=R.get(j,0)-z*x
            if f:R[j]=f
            else:R.pop(j,None)
        for j,x in w.items():
            f=PP.get(j,0)-z*x
            if f:PP[j]=f
            else:PP.pop(j,None)
    return p,PP
H={};hit=False;t=0;C0=[]
for d in range(a.max_degree-1):
    for v in combinations_with_replacement(range(n),d):
      e=tuple(v.count(i) for i in range(n))
      for z,r in enumerate(E0):
        q,w=reduce({tuple(i+j for i,j in zip(f,e)):c for f,c in r.items()},H,{(z,e):Fraction(1)});t+=1
        if not q:continue
        k=max(q,key=monom);h=q[k];H[k]=({m:c/h for m,c in q.items()},{j:c/h for j,c in w.items()})
        if k==Z:
            hit=True;C0=[dict(eq=indices[i],monomial=e,coeff=str(c/h)) for (i,e),c in w.items()];break
      if hit or t>=a.max_multiply:break
    print('degree',d+2,'rank',len(H),'processed',t,'unit',hit,flush=True)
    if hit or t>=a.max_multiply:break
O=dict(gauge=a.gauge,ell=a.ell,free_Q=a.free_Q,rank_linear=W.cols-n,affine=n,commutator_equations=len(E0),
       exact_degree=d+2,rank_XL=len(H),processed=t,unit=hit,certificate=C0,coordinates=dict(P_basis=I,Q_basis=J,affine_vars=list(map(str,x))))
Path(a.out).write_text(json.dumps(O,indent=2));print(O,flush=True)
