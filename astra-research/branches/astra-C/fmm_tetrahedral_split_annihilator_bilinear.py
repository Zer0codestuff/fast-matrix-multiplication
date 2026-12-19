"""Necessary annihilator equations for any true 5-orbit split, all central ranks."""
from itertools import product,combinations_with_replacement
from pathlib import Path
import numpy as np
from sympy import Matrix, Rational, symbols, expand, groebner, factor
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()]
U=V[11:15]
I=Matrix([int(i in (0,4,8)) for i in range(9)])
Y=list(combinations_with_replacement(range(9),2))
def v(A):return Matrix([A[i,j] for i,j in Y])
def sym(u,w):return u*w.T+w*u.T
def cube2(U):
 M=[Matrix(u.tolist()) for u in U]
 return [v(sym(M[i],M[j])) for i,j in combinations_with_replacement(range(3),2)]
U0=[Matrix(u.tolist()) for u in U[0]]
SS=Matrix.hstack(*(q for o in U for q in cube2(o)))
E=[Matrix.eye(9)[:,i] for i in range(9)]
T=Matrix.hstack(*(v(sym(u,e)) for u in U0 for e in E))
C=[v(Matrix(np.einsum('i,ijk->jk',np.array((Matrix(B.tolist())*u).T.tolist(),dtype=int).ravel(),T0).tolist())) for u in U0]
M=SS.row_join(T)
N=Matrix.hstack(*M.T.nullspace()).T
F=N*Matrix.hstack(*C)
O=dict(symmetric_local_sum_rank=SS.rank(),expanded_linear_span_rank=M.rank(),class_map_rank=F.rank(),
       class_map=F.tolist(),possible_linear_kernel=[list(map(str,f)) for f in F.nullspace()])
print({k:v for k,v in O.items() if k!='class_map'},flush=True)
if F.rank()<3:
    B0=Matrix.hstack(*SS.T.nullspace()).T
    X=F.nullspace()
    V0=Matrix([[int(j in (0,4,8)) for j in range(9)]])
    L=V0.nullspace()
    # Quotient the traceless adjustments modulo U0.
    W0=Matrix.hstack(*U0)
    k=3;Q=[]
    for z in L:
        if W0.row_join(z).rank()>k:
            Q.append(z);W0=W0.row_join(z);k+=1
    assert len(Q)==5
    sol=[]
    for j in range(len(X)):
        yy=symbols('y:'+str(len(X)-j-1));x=X[j]+sum((s*z for s,z in zip(yy,X[j+1:])),Matrix.zeros(3,1))
        tt=symbols('t:5');t=I/3+sum((s*z for s,z in zip(tt,Q)),Matrix.zeros(9,1))
        u=Matrix.hstack(*U0)*x
        G=B0*(Matrix.hstack(*C)*x-v(sym(t,u)))
        E0=[expand(f) for f in G if expand(f)]
        W=groebner(E0,*tt,*yy,order='grevlex')
        sol.append(dict(chart=j,groebner=[str(z.as_expr()) for z in W.polys],equations=[str(g) for g in E0]))
        print('chart',j,sol[-1]['groebner'],flush=True)
    O['charts']=sol
    O['second_charts']=[]
    Tflat=Matrix(T0.reshape(9,81).tolist())
    BB=Matrix(B.tolist())
    Umat=Matrix.hstack(*U0)
    for j,S in enumerate(sol):
        old=tt+symbols('y:'+str(len(X)-j-1))
        gs=[z for z in S['equations']]
        from sympy import sympify,solve
        ss=solve([sympify(z) for z in gs],old,dict=True)
        for sub in ss:
            tx=t.subs(sub,simultaneous=True)
            xx=X[j]
            free=sorted(tx.free_symbols,key=str)
            uv=symbols('u:2')
            ux=sum((s*z for s,z in zip(uv,[u for k,u in enumerate(U0) if k!=j])),Matrix.zeros(9,1))
            Yx=tx+ux
            ey=BB*Yx
            S0=Matrix(9,9,list(ey.T*Tflat))
            HH=tx*tx.T+sym(tx,ux)
            eq=[expand(z) for z in B0*v(S0-HH)]
            eq=[q for q in eq if q]
            G=groebner(eq,*free,*uv,order='grevlex')
            result=dict(chart=j,first_form=list(map(str,Umat*xx)),t=list(map(str,tx)),u=list(map(str,ux)),
                  equations=list(map(str,eq)),vars=list(map(str,free+list(uv))),
                  groebner=[str(z.as_expr()) for z in G.polys],
                  param=[{str(a):str(b) for a,b in q.items()} for q in solve(eq,free+list(uv),dict=True)])
            O['second_charts'].append(result)
            print('second',j,result['groebner'],result['param'],flush=True)
Path(a.out).write_text(json.dumps(O,indent=2,default=str))
