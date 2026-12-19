"""Simultaneous cubic corrections on the rank-seven annihilator plane C160."""
from itertools import product,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from sympy import Matrix, Rational, symbols, expand, factor, QQ, linsolve, sympify, gcd, solve
from sympy.polys.matrices import DomainMatrix
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=Matrix(np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2]).reshape(9,81).tolist())
B=Matrix(np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()].tolist())
U=V[11:15]
I=Matrix([int(i in (0,4,8)) for i in range(9)])
Y=list(combinations_with_replacement(range(9),2))
def v(A):return Matrix([A[i,j] for i,j in Y])
def sym(u,w):return u*w.T+w*u.T
def cube2(U):
 M=[Matrix(u.tolist()) for u in U]
 return [v(sym(M[i],M[j])) for i,j in combinations_with_replacement(range(3),2)]
def cubic(v):
 return Matrix(sum(np.einsum('i,j,k->ijk',*q) for q in set(permutations(tuple(map(tuple,v))))).reshape(9,81).tolist())
S=[cubic([U[k][j] for j in c]) for k in range(1,4) for c in combinations_with_replacement(range(3),3)]
W=Matrix.hstack(*Matrix.hstack(*cube2(U[0])).T.nullspace()).T
data=json.loads(Path('C-FMM-160-all-split-annihilator-bilinear.json').read_text())
out={}
for j in range(3):
 Q=next(z for z in data['second_charts'] if z['chart']==j)
 p=min(Q['param'],key=len)
 f=lambda w: sympify(w).subs({symbols(k):sympify(v) for k,v in p.items()})
 u0=Matrix([f(z) for z in Q['first_form']])
 t=Matrix([f(z) for z in Q['t']])
 u=Matrix([f(z) for z in Q['u']])
 h=list(t.free_symbols)
 assert len(h)<=1
 if h:t=t.subs(h[0],symbols('h'))
 h=symbols('h')
 def C(T,q):return Matrix(9,9,list((B*q).T*T))
 f1=lambda T:W*v(C(T,u0))
 f2=lambda T:W*v(C(T,t+u))
 A=Matrix.hstack(*(f1(T).col_join(f2(T)) for T in S))
 Rhs=(W*v(sym(t,u0))-f1(T0)).col_join(W*v(t*t.T+sym(t,u))-f2(T0))
 Z=A.row_join(Rhs).applyfunc(expand)
 D=QQ.frac_field(h)
 DM=DomainMatrix.from_Matrix(Z).convert_to(D)
 _,cols=DM.rref()
 rank=len(cols);nr=rank-int(Z.cols-1 in cols)
 O=dict(chart=j,first_form=list(map(str,u0)),t=list(map(str,t)),u=list(map(str,u)),rank=nr,augmented_rank=rank)
 # Constant syzygies for both coefficient matrices may cut the parameter uniformly.
 LM=A.subs(h,0).row_join(A.diff(h))
 N=LM.T.nullspace()
 ws=[expand((w.T*Rhs)[0]) for w in N]
 g=0;cert=[]
 for i,w in enumerate(ws):
    if not w:continue
    q=gcd(g,w)
    if q!=g:
        cert.append(dict(value=str(factor(w)),vector=list(map(str,N[i]))));g=q
 O['constant_left_nullspace_gcd']=str(factor(g))
 O['constant_witnesses']=cert
 if g!=1:
    Mc=DM.extract(range(Z.rows),list(cols))
    _,rows=Mc.transpose().rref();X=Mc.extract(list(rows),range(len(cols)))
    det0=X.det();assert det0
    d=factor(D.to_sympy(det0))
    O['minor']=str(d);O['minor_rows']=list(rows);O['minor_cols']=list(cols)
    O['exceptional_ranks']=[]
    for q in solve(d,h):
        T=Z.subs(h,q)
        nr0=T[:,:-1].rank();rank0=T.rank()
        Ex=dict(h=str(q),rank=nr0,augmented_rank=rank0)
        if nr0==rank0:
            sol0=list(linsolve((T[:,:-1],T[:,-1]),symbols('s:30')))
            assert len(sol0)==1
            Ex['solution']=list(map(str,sol0[0]))
            Ex['free_symbols']=sorted(map(str,set().union(*(w.free_symbols for w in sol0[0]))))
        O['exceptional_ranks'].append(Ex)
 if nr==rank:
    sol=list(linsolve((A,Rhs),symbols('s:30')))
    assert len(sol)==1
    O['solution']=list(map(str,sol[0]))
    O['free_symbols']=sorted(map(str,set().union(*(w.free_symbols for w in sol[0]))))
 out[str(j)]=O
 print(O,flush=True)
 Path(a.out).write_text(json.dumps(out,indent=2))
