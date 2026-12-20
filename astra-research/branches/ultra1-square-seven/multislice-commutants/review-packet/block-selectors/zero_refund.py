#!/usr/bin/env python3
"""Materialize all-active no-helper free refunds at and below the size threshold."""
from itertools import product
from pathlib import Path
import json
from build import eye,cols,add,mul,inv,companion,paid_matrix

H=Path(__file__).resolve().parent

def ray_chart(M):
    sign=next(d for d in (-1,1) if (M+2*d)%5==0)
    x=-(M+2*sign)//5
    y=2*x+sign
    assert x<=-2
    A=[[1,0],[0,1],[1,1],[1,2],[1,-1],[y,-x]]
    B=[[1,0],[0,1],[-1,-1],[x,y],[1,-1],[-2,1]]
    w=[-M-1,-M-1,-1,-1,1,1]
    return A,B,w

def block(A):
    if not A:return []
    s=len(A[0])
    return [[A[h][i][j] if h==k else 0 for k,j in product(range(len(A)),range(s))]
            for h,i in product(range(len(A)),range(s))]

def neg(A):
    return [[-q for q in u] for u in A]

def lift(A,s):
    return [[A[j][i]*int(k==l) for j,l in product(range(len(A)),range(s))]
            for i,k in product(range(2),range(s))]

def unit_pivots(M):
    """Integer row/column operations, stopping once no further unit pivot exists."""
    T=[u[:] for u in M];n=len(T); U=eye(n);V=eye(n)
    def xrow(a,b):
        for W in T,U:W[a],W[b]=W[b],W[a]
    def xcol(a,b):
        for W in T,V:
            for row in W:row[a],row[b]=row[b],row[a]
    def arow(a,b,c):
        for W in T,U:W[a]=[x+c*y for x,y in zip(W[a],W[b])]
    def acol(a,b,c):
        for W in T,V:
            for row in W:row[a]+=c*row[b]
    for k in range(n):
        pos=next(((i,j) for i in range(k,n) for j in range(k,n) if T[i][j]),None)
        if pos is None:return k,U,V
        xrow(k,pos[0]);xcol(k,pos[1])
        while True:
            restart=False
            for i in range(k+1,n):
                if not T[i][k]:continue
                q,r=divmod(T[i][k],T[k][k]);arow(i,k,-q)
                if r:
                    xrow(i,k);restart=True;break
            if restart:continue
            for j in range(k+1,n):
                if not T[k][j]:continue
                q,r=divmod(T[k][j],T[k][k]);acol(j,k,-q)
                if r:
                    xcol(j,k);restart=True;break
            if restart:continue
            if abs(T[k][k])==1:
                if T[k][k]==-1:
                    T[k]=[-x for x in T[k]];U[k]=[-x for x in U[k]]
                break
            pos=next(((i,j) for i in range(k+1,n) for j in range(k+1,n) if T[i][j]%T[k][k]),None)
            if pos is None:return k,U,V
            arow(k,pos[0],1)
    return n,U,V

def tape(M,s):
    A,B,w=ray_chart(M)
    X=eye(s)
    exact=pow(2,s,M) in (1,M-1)
    if exact:
        T=paid_matrix(M,s);Y,Z=T['Y'],T['Z']
    else:
        Y=companion([-1]+[0]*(s-1)+[1]);Z=add(X,Y,2,M)
    frames=[neg(Z),neg(Z),neg(X),neg(Y),X,Y]
    Dt=block(frames[2:])
    P=mul(lift(A[2:],s),Dt)
    Q=mul(Dt,cols(lift(B[2:],s)))
    P0=[u[:2*s] for u in P];P1=[u[2*s:] for u in P]
    R=neg(mul(inv(P0),P1))+eye(2*s)
    S=neg(mul(Q[:2*s],inv(Q[2*s:])))
    L=[u+v for u,v in zip(eye(2*s),S)]
    K=mul(mul(L,Dt),R)
    if exact:
        R=mul(R,inv(K));r=2*s
    else:
        r,U,V=unit_pivots(K);assert r==2*s-2
        L=mul(U[:r],L);R=mul(R,[row[:r] for row in V])
    assert mul(mul(L,Dt),R)==eye(r)
    T=[]
    for h in range(6):
        for i,j in product(range(s),repeat=2):
            a=[[k*s+i,0,x] for k,x in enumerate(A[h]) if x]
            b=[[k*s+j,0,y] for k,y in enumerate(B[h]) if y]
            if h>=2:
                p=(h-2)*s+i;q=(h-2)*s+j
                a += [[2*s+k,1,L[k][p]] for k in range(r) if L[k][p]]
                b += [[2*s+k,1,R[q][k]] for k in range(r) if R[q][k]]
            c=[[i*s+j,0,w[h]]]
            if frames[h][i][j]:c.append([s*s,-2,frames[h][i][j]])
            T.append([a,b,c])
    out=dict(M=M,s=s,perfect=exact,refund=r,native_shape=[s,2,s],dims=[2*s+r,2*s+r,s*s+1],
             A=A,B=B,c=w,paid=0,original_outer_blocks=6,scalar_terms=len(T),gates=T)
    return out

def main():
    for M,s in ((17,4),(17,5),(27,8),(27,9),(33,5),(33,6)):
        T=tape(M,s)
        (H/f'zero-refund-M{M}-s{s}.json').write_text(json.dumps(T,separators=(',',':'))+'\n')
        print(dict(M=M,s=s,refund=T['refund'],micro_products=T['scalar_terms']),flush=True)
if __name__=='__main__':main()
