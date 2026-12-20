#!/usr/bin/env python3
"""Build exact matrix-block paid selectors and Laurent refund tapes."""
import argparse
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
import json

H=Path(__file__).resolve().parent

def eye(s):
    return [[int(i==j) for j in range(s)] for i in range(s)]

def cols(A):
    return [list(u) for u in zip(*A)]

def mul(A,B):
    return [[sum(x*y for x,y in zip(u,v)) for v in zip(*B)] for u in A]

def add(A,B,a=1,b=1):
    return [[a*x+b*y for x,y in zip(u,v)] for u,v in zip(A,B)]

def inv(A):
    n=len(A)
    W=[[Fraction(x) for x in u+v] for u,v in zip(A,eye(n))]
    for j in range(n):
        k=next(k for k in range(j,n) if W[k][j])
        W[j],W[k]=W[k],W[j]
        t=W[j][j]; W[j]=[x/t for x in W[j]]
        for k in range(n):
            if k!=j and W[k][j]:
                t=W[k][j];W[k]=[x-t*y for x,y in zip(W[k],W[j])]
    out=[u[n:] for u in W]
    assert all(x.denominator==1 for u in out for x in u)
    return [[int(x) for x in u] for u in out]

def xgcd(a,b):
    if b==0:return (abs(a),1 if a>=0 else -1,0)
    d,u,v=xgcd(b,a%b)
    return d,v,u-(a//b)*v

def companion(poly):
    n=len(poly)-1; assert poly[-1]==1
    Y=[[int(i==j+1) for j in range(n)] for i in range(n)]
    for i in range(n):Y[i][-1]=-poly[i]
    return Y

def chart(M):
    A=[[1,0,2],[0,1,M]]
    B=[[2*M+1,M,-3*M-1],[2,1,-3]]
    w=[3,3*M+1,1]
    return cols(A),cols(B),w

def paid_matrix(M,s):
    assert M>=3 and M%2 and s>=2
    sign=next((x for x in (-1,1) if pow(2,s,M)==x%M),None)
    if sign is not None:
        delta=sign-2**s-M**s
        assert delta%(2*M)==0
        C=[0]*(s+1); C[0]=(-1)**s;C[-1]=1
        if s==2:C[1]=-(delta//(2*M))
        else:
            a,b=2**(s-1)*M,2*M**(s-1)
            g,u,v=xgcd(a,b);assert g==2*M
            C[s-1]=-u*(delta//g);C[1]=(-1)**(s-1)*v*(delta//g)
        Y=companion(C)
        Z=add(eye(s),Y,2,M)
        return dict(M=M,s=s,perfect=True,sign=sign,polynomial=C,Y=Y,Z=Z)
    C=[-1]+[0]*(s-1)+[1]
    Y=companion(C)
    H0=add(eye(s),Y,2,M)
    ell=[(-1)**(i+s-1)*2**i*M**(s-1-i) for i in range(s)]
    a,b=ell[0],ell[-1]; g,u,v=xgcd(a,b); assert g==1
    delta=1-(2**s-(-M)**s)
    w=[0]*s; w[0]=delta*u-b;w[-1]=delta*v+a
    assert gcd(w[0],w[-1])==1
    Z=[row[:-1]+[row[-1]+x] for row,x in zip(H0,w)]
    return dict(M=M,s=s,perfect=False,sign=1,polynomial=C,Y=Y,Z=Z,primitive_residual=w)

def cross(A):
    a,b,c=A[0];x,y,z=A[1]
    return [b*z-c*y,c*x-a*z,a*y-b*x]

def pad():
    a,b,w=chart(3)
    a=mul([[1,2],[1,3]],[[w[i]*u for i,u in enumerate(row)] for row in cols(a)])
    b=mul([[3,-1],[-2,1]],cols(b))
    u=cross(b);v=[-x for x in cross(a)]
    assert sum(x*y for x,y in zip(u,v))==-1
    return [[1,0],[0,1]]+cols(a),[[1,0],[0,1]]+cols(b),[2,2,-1,-1,-1],[0,0]+u,[0,0]+v

def tape(M,s,p):
    D=paid_matrix(M,s);assert D['perfect']
    Y,Z=D['Y'],D['Z']
    Yi,Zi=inv(Y),inv(Z)
    L=eye(s)+[[-v for v in row] for row in Yi]
    G0=[[M*x for x in u]+[-2*v for v in w] for u,w in zip(mul(Y,Zi),Zi)]
    # Right gauge P^{-1}⊗I: P = [[1,-2],[-M,2*M+1]].
    P=[[2*M+1,2],[M,1]]
    R=[[P[i//s][j//s]*int(i%s==j%s) for j in range(2*s)] for i in range(2*s)]
    G=mul(G0,R)
    a,b,w=chart(M)
    aa,bb,ww,uu,vv=pad()
    n=2+2*p; h=n*s
    rows=[]
    for i in range(3):rows.append((a[i]+[0]*(2*p),b[i]+[0]*(2*p),w[i],(eye(s),Yi,Zi)[i],None,0,0))
    for j in range(p):
        for i in range(5):
            def embed(c):return [0]*(2+2*j)+c+[0]*(2*(p-j-1))
            rows.append((embed(aa[i]),embed(bb[i]),ww[i],add(eye(s),eye(s),int(i<2),-int(i>=2)),j,uu[i],vv[i]))
    gates=[]
    for A,B,c,F,which,u,v in rows:
        for i,j in product(range(s),repeat=2):
            X=[[s*k+i,0,x] for k,x in enumerate(A) if x]
            Y=[[s*k+j,0,y] for k,y in enumerate(B) if y]
            if u:X.append([h+s*which+i,1,u])
            if v:Y.append([h+s*which+j,1,v])
            C=[[s*i+j,0,c]]
            if F[i][j]:C.append([s*s,-2,F[i][j]])
            gates.append([X,Y,C])
    for k in range(s):
        X=[[i,0,L[i][k]] for i in range(2*s) if L[i][k]]
        Y=[[j,0,G[k][j]] for j in range(2*s) if G[k][j]]
        gates.append([X,Y,[[s*s,-2,-1]]])
    out=dict(M=M,s=s,pads=p,native_shape=[s,n,s],refund=p*s,paid=s,
             dims=[h+p*s,h+p*s,s*s+1],original_outer_blocks=len(rows),scalar_terms=len(gates),gates=gates)
    return out

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--scale',type=int,default=5,help='max e in 3**e synthetic family')
    args=parser.parse_args()
    mode=[('binary',d,2**d+1,d) for d in range(1,11)]
    mode += [('ternary',e,3**e,3**(e-1)) for e in range(1,args.scale+1)]
    fixtures=[]
    for family,i,M,d in mode:
        for s in sorted({2,3,4,5,d,d+1,2*d}):
            if s<2 or s>100:continue
            w=paid_matrix(M,s);w.update(family=family,parameter=i,threshold=d)
            fixtures.append(w)
    (H/'block-witnesses.json').write_text(json.dumps(fixtures,separators=(',',':'))+'\n')
    for M,s,p in [(3,2,1),(5,2,1),(9,3,1),(9,3,2),(17,4,1),(33,5,1)]:
        W=tape(M,s,p)
        (H/f'refund-M{M}-s{s}-p{p}.json').write_text(json.dumps(W,separators=(',',':'))+'\n')
    print({'generated_block_witnesses':len(fixtures),'generated_refund_tapes':6})

if __name__=='__main__':main()
