"""Recover a rational 10D commutative Frobenius extension from exact slice curvature."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix, symbols, expand, factor, Rational, linsolve
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--points',default='1,1,1;-1,-1,-1;2,3,5;2,2,2');a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=Matrix(np.eye(9,dtype=int)[np.arange(9).reshape(3,3).T.ravel()].tolist())
BB=list(combinations(range(9),2));U=V[11:15,1]
n=9
def tensor(t):
 T=T0.copy()
 for x,u in zip(t,U):T=T+x*np.einsum('i,j,k->ijk',u,u,u)
 return T
def cat(M):
 return Matrix.vstack(*(z.T for z in M)) if M else Matrix.zeros(0,9)
def recover(A):
 T=[Matrix(A[i].tolist()) for i in range(9)]
 L=[B*v for v in T]
 Ks=[[u*B*v-v*B*u for v in T] for u in T]
 V=[]
 for i in range(n):
    C=cat([a for K in Ks[i] if K!=Matrix.zeros(n) for a in K.T.nullspace()])
    if not C.rows:V.append(None);continue
    D=C.nullspace()
    assert len(D)==1,(i,len(D));V.append(D[0])
 def ratio(i,j):
    if V[i] is None or V[j] is None:return None
    D=V[i]*V[j].T-V[j]*V[i].T
    if D==Matrix.zeros(n):return None
    q=next(m for m in range(81) if D[m]);r=Ks[i][j][q]/D[q]
    assert Ks[i][j]==r*D and r
    return r
 rn=[[ratio(i,j) for j in range(n)] for i in range(n)]
 i,j,k=next((i,j,k) for i,j,k in combinations(range(n),3) if rn[i][j] and rn[i][k] and rn[j][k])
 c=rn[i][j]*rn[i][k]/rn[j][k];alpha=[None]*n
 alpha[i]=1;alpha[j]=rn[i][j]/c
 for m in range(n):
    if V[m] is None:continue
    if rn[i][m] is not None:alpha[m]=rn[i][m]/c
    elif rn[j][m] is not None:alpha[m]=rn[j][m]/(c*alpha[j])
    assert alpha[m] is not None
 HH=[(alpha[m]*V[m] if V[m] is not None else Matrix.zeros(n,1)) for m in range(n)]
 H=Matrix.hstack(*HH);assert H.T==H
 assert all(Ks[i][j]==c*(HH[i]*HH[j].T-HH[j]*HH[i].T) for i,j in BB)
 eta=-1/c
 b=symbols('b:9')
 eq=[q for i,j in BB for q in H0(i,j,L,B,HH,b,eta)]
 bh=list(linsolve(eq,b))
 assert len(bh)==1 and all(not u.free_symbols for u in bh[0])
 b=Matrix([list(bh[0])])
 M=[L[i].row_join(B*HH[i]).col_join((HH[i].T/eta).row_join(Matrix([[b[i]/eta]]))) for i in range(n)]
 z=symbols('z')
 N=(B*H).row_join(B*b.T).col_join((b/eta).row_join(Matrix([[z/eta]])))
 C=[expand(q) for A in M for q in (A*N-N*A)]
 hh=list(linsolve(C,z));assert len(hh)==1 and not hh[0][0].free_symbols
 N=N.subs(z,hh[0][0])
 assert all(M[i]*M[j]==M[j]*M[i] for i,j in BB)
 assert all(A*N==N*A for A in M)
 I=sum((M[i] for i in (0,4,8)),Matrix.zeros(10));assert I==Matrix.eye(10)
 phi=None
 for i in range(1,9):
    D=sum((v*(i+1)**k for k,v in enumerate(M+[N])),Matrix.zeros(10))
    p=D.charpoly().as_expr()
    q=p.diff()
    from sympy import gcd
    if gcd(p,q)==1:phi=(D,p);break
 assert phi is not None
 D,p=phi
 z=p.free_symbols.pop()
 from sympy import factor_list
 fac=factor_list(p)[1]
 out=dict(c=str(c),eta=str(eta),H=[[str(x) for x in r] for r in H.tolist()],
          b=list(map(str,b)),height=str(hh[0][0]),charpoly=str(factor(p)),
          degrees=[int(q.as_poly().degree()) for q,k in fac])
 if all(q.as_poly().degree()==1 for q,k in fac):
    Gram=B.row_join(Matrix.zeros(n,1)).col_join(Matrix.zeros(1,n).row_join(Matrix([[eta]])))
    Unit=Matrix([int(i in (0,4,8)) for i in range(10)])
    terms=[]
    for q,k in fac:
        root=-q.subs(z,0)/q.diff(z)
        E=(D-root*Matrix.eye(10)).nullspace()[0]
        u=(E.T*Gram*Unit)[0]/(E.T*Gram*E)[0]
        e=E*u;form=(e.T*Gram)/(e.T*Gram*e)[0]
        terms.append(dict(weight=str((e.T*Gram*e)[0]),factor=list(map(str,form[:9]))))
    out['cubes']=terms
 return out
def H0(i,j,L,B,HH,b,eta):
 return L[i]*B*HH[j]-L[j]*B*HH[i]+(b[j]*B*HH[i]-b[i]*B*HH[j])/eta
out={}
for s in a.points.split(';'):
 q=list(map(Rational,s.split(',')));q.append(1/np.prod(q))
 try:r=recover(tensor(q))
 except (AssertionError,StopIteration) as e:
    import traceback
    r={'failed':repr(e),'where':traceback.format_exc()}
 out[tuple(map(str,q)).__repr__()]=r
 print(s,r.get('eta'),r.get('degrees'),r.get('failed'),flush=True)
 Path(a.out).write_text(json.dumps(out,indent=2))
