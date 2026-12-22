#!/usr/bin/env python3
"""Rank-four elliptic/commuting slice test in four three-tetrad chart L-shapes."""
from pathlib import Path
from itertools import combinations
from sympy import Matrix,diag,zeros,symbols,Poly,groebner,factor
from verify_D873_DPS48_full_tangent import raw
import json

def coord(M,N):
 s=list(M.T.rref()[1]);q=M[s,:].inv()*N[s,:];assert M*q==N
 return q

def main():
 P=json.loads(Path('scout-D1017-DPS48-core-tetrad-tangents.json').read_text())
 T,_,_=raw();T=[[Matrix(16,1,list(map(int,v))) for v in x]for x in T]
 G=P['tetrads']
 z=symbols('a b c d')
 out=[]
 for a,(ids,o) in enumerate([((1,2,0),(2,0,1)),((1,3,0),(2,1,0)),((2,0,3),(2,1,0)),((2,1,3),(2,0,1))]):
    F,B,U=[G[i]for i in ids]
    A0,B0,C0=[Matrix.hstack(*(T[i][o[j]] for i in S))for j,S in enumerate((F+B,F+B,B+U))]
    U0=coord(A0,Matrix.hstack(*(T[i][o[0]]for i in U)))
    U1=coord(B0,Matrix.hstack(*(T[i][o[1]]for i in U)))
    W=coord(C0,Matrix.hstack(*(T[i][o[2]]for i in F)))
    assert not any(U1[:4,:]) and not any(W[4:,:])
    assert sorted(tuple(j for j in range(4)if U0[j,i])for i in range(4))==[(0,),(1,),(2,),(3,)]
    c=[next(j for j in range(4)if U0[j,i])for i in range(4)]
    alpha=U0[4:,:].T.nullspace()
    assert alpha
    aa=next(v for k in range(1,100)if all(v:=sum((k**i*b for i,b in enumerate(alpha)),zeros(4,1))))
    Ai=diag(*aa).inv()
    Z=[]
    for j in range(4):
       D0=zeros(4,4);D0[j,j]=1
       for k in range(4):
         D0+=z[k]*U0[4+j,k]*(U1[4:,k]*W[:4,c[k]].T)
       Z.append(D0*Ai)
    Q=set()
    for i,j in combinations(range(4),2):
       for d in Z[i]*Z[j]-Z[j]*Z[i]:
        X=Poly(d,*z)
        if X:Q.add(X.monic().as_expr())
    Q=sorted(Q,key=str)
    gg=groebner(Q,*z)
    print(a,'alpha',list(aa),'f',c,'poly',len(Q),'Grobner',list(gg),flush=True)
    out.append(dict(ids=ids,mode_order=o,F=F,B=B,U=U,alpha=list(map(str,aa)),matching=c,
      F_C= [list(map(str,k))for k in W[:4,:].tolist()],
      U_A=[list(map(str,k))for k in U0.tolist()],U_B=[list(map(str,k))for k in U1.tolist()],
      commutator_groebner=list(map(str,gg))))
 Path('scout-D1019-DPS48-packet-commutator-curves.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
