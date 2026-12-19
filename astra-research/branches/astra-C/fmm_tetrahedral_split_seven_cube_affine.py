"""Exact affine seven-cube target at the three surviving annihilator planes."""
from itertools import product,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from sympy import Matrix, Rational, symbols, expand, factor, QQ, linsolve, sympify
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=Matrix(np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2]).reshape(9,81).tolist())
B=Matrix(np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()].tolist())
U=V[11:15]
I=Matrix([int(i in (0,4,8)) for i in range(9)])
Y=list(combinations_with_replacement(range(9),2))
MON=list(combinations_with_replacement(range(3),3))
def cubic(v):
 # Rational exact, works with integer inputs and FRACTION in A.
 T=Matrix.zeros(9,81)
 for Q in set(permutations(tuple(map(tuple,v)))):
    x,y,z=[Matrix(q) for q in Q]
    T+=x*Matrix(1,81,list(y*z.T))
 return T
def push(C,L):
 X=C.reshape(1,729)
 A=[]
 for j in range(9):
    AA=Matrix(9,9,list(C[j,:]))
    A.append(L*AA*L.T)
 return [sum((L[i,j]*A[j] for j in range(9)),Matrix.zeros(7)) for i in range(7)]
S=[cubic([U[k][j] for j in c]) for k in range(1,4) for c in MON]
D=json.loads(Path('C-FMM-161-split-simultaneous-cubic-corrections.json').read_text())
out={}
for j in range(3):
 q=D[str(j)];q0=q['exceptional_ranks'][0];assert q0['rank']==q0['augmented_rank']
 h=sympify(q0['h']);u0=Matrix(list(map(sympify,q['first_form'])))
 t=Matrix([sympify(w).subs(symbols('h'),h) for w in q['t']])
 u=Matrix(list(map(sympify,q['u'])))
 x=B*u0;y=B*(t+u)
 K=Matrix.vstack(x.T,y.T)
 A=Matrix.hstack(*(Matrix(w.tolist()) for w in U[0]),t)
 XR=Matrix.hstack(*K.nullspace())
 Q=K*A
 D0=A*Matrix.hstack(*Q.nullspace())
 assert D0.shape==(9,2)
 W=D0
 for v in XR.columnspace():
    if W.row_join(v).rank()>W.cols:W=W.row_join(v)
 assert W.cols==7
 # Choose integer-ish exact left coordinates (not an orthogonal projection).
 _,ids=W.T.rref()
 LL=Matrix.eye(9)[list(ids),:]
 L=(LL*W).inv()*LL
 assert L*W==Matrix.eye(7)
 # Factorability necessary: in constrained slots P has only xyz involving one variable.
 M=[sympify(v) for v in q0['solution']]
 z=[]
 for k in range(3):
    u0s=M[10*k:10*k+10]
    P0=[(3 if m==(0,1,2) else 0)-len(set(permutations(m)))*r for m,r in zip(MON,u0s)]
    for l in range(3):
        which=[n for n,m in enumerate(MON) if l in m and P0[n]!=0]
        if which==[4]:
            m=[v for v in range(3) if v!=l]
            for i0 in m:
                z.append(u0s[MON.index((i0,i0,i0))])
            break
 free=sorted(set().union(*(w.free_symbols for w in M)),key=str)
 if z:
    zs=list(linsolve(z,*free))
    assert len(zs)==1
    ss=dict(zip(free,zs[0]))
    M=[w.subs(ss,simultaneous=True) for w in M]
 Y0=T0+sum((m*T for m,T in zip(M,S)),Matrix.zeros(9,81))
 AC=[cubic([A[:,r] for r in s]) for s in combinations_with_replacement(range(4),3)]
 Q0=Matrix.hstack(*(Matrix(162,1,list(K*C)) for C in AC))
 b=Matrix(162,1,list(K*Y0))
 Z=list(linsolve((Q0,b),symbols('c:20')))
 O=dict(chart=j,annihilator=K.tolist(),W=W.tolist(),left=L.tolist(),removed_factor_constraints=list(map(str,z)))
 if not Z:
    O['no_regular_cube_support']=True
 else:
    assert len(Z)==1
    TR=Y0-sum((m*C for m,C in zip(Z[0],AC)),Matrix.zeros(9,81))
    assert (K*TR).applyfunc(expand)==Matrix.zeros(2,81)
    R0=push(TR,L)
    AL=(I.T*W).tolist()[0]
    BR=sum((r*S for r,S in zip(AL,R0)),Matrix.zeros(7))
    fs=sorted(set().union(*(w.free_symbols for w in TR)),key=str)
    O['parameters']=list(map(str,fs))
    O['slices']=[[[str(expand(v)) for v in row] for row in r.tolist()] for r in R0]
    O['B_reg']=[[str(expand(v)) for v in row] for row in BR.tolist()]
    O['B_det']=str(factor(BR.det(method='domain-ge')))
    O['central_coordinates']=list(map(str,AL))
    print(j,len(fs),O['B_det'],z,flush=True)
 out[str(j)]=O
 Path(a.out).write_text(json.dumps(out,indent=2,default=str))
