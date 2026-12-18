#!/usr/bin/env python3
'''Certify ambient-isotopy dyadic denominator count along the public rank16 rational axes.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,time
from residual_public_rank16_verify_rational_curves import trim,add,mul,gcd,lcm,quo,ev
from residual_public_rank16_ambient_support import ambient_curve
from residual_public_rank16_two_step import decode
from residual_public_rank16_dyadic_curves import reciprocal,range_P
from fractional_term_graph import cycle_trace,PATTERNS
D=Path(__file__).resolve().parent

def times(A,B):
    C=[() for _ in range(16)]
    for i,k,j in product(range(4),repeat=3):
        a,b=A[4*i+k],B[4*k+j]
        if a and b:C[4*i+j]=add(C[4*i+j],mul(a,b))
    return C

def trace(P):
    A=P[0]
    for B in P[1:]:A=times(A,B)
    t=()
    for k in range(4):t=add(t,A[5*k])
    return t

def poly_term(U):
    D0=(F(1),);T=[]
    for f in U:
        d=(F(1),)
        for a,b in f:d=lcm(d,b)
        T.append([mul(a,quo(d,b)) for a,b in f]);D0=mul(D0,d)
    return D0,T

def edge_polys(Z,F0):
    A=[poly_term(U) for U in Z]
    B=[((F(1),),[[trim([F(c)]) for c in f] for f in T]) for T in F0]
    V=[]
    for i,j in product(range(len(A)),range(len(B))):
        e,X=A[i];_,Y=B[j];U=(X,Y);X0=([tuple(x[0] if x else F(0) for x in f) for f in X],F0[j]);e0=e[0]
        if not e0:continue
        for plan in PATTERNS:
            h=F(1)
            for x in plan:h*=cycle_trace([X0[m][k] for k,m in x])
            v=h/e0
            if v.denominator%2:continue
            p=(F(1),)
            for x in plan:p=mul(p,trace([U[m][k] for k,m in x]))
            assert p[0]/e0==v
            g=gcd(p,e);a=quo(p,g);b=quo(e,g);V.append((i,j,a,b,plan));break
    return V

def matching(E):
    M={};X=[[] for i in range(16)]
    for i,j in E:X[i].append(j)
    def go(i,S):
        for j in X[i]:
            if j in S:continue
            S.add(j)
            if j not in M or go(M[j],S):M[j]=i;return True
        return False
    for i in range(16):go(i,set())
    return M

def scan(E,d=16):
    covered=[];bad=[];visits=0
    for rc in (0,1):
        X=[(i,j,*(reciprocal(a,b) if rc else (a,b))) for i,j,a,b,_ in E]
        Q=[(0,rc)]
        while Q:
            r,k=Q.pop();visits+=1
            def neg(a,b):
                _,u=range_P(a,r,k);v,_=range_P(b,r,k);return u-v<0
            M=matching([(i,j) for i,j,a,b in X if neg(a,b)])
            if len(M)==16:covered.append((rc,r,k,sorted((i,j) for j,i in M.items())));continue
            if k>=d:bad.append([rc,r,k,len(M)]);continue
            Q.append((r,k+1));Q.append((r+(1<<k),k+1))
    return covered,bad,visits

def main():
    n='4x4x4_48_201';R=json.loads((D/(n+'_residual_8cube.json')).read_text());A=json.loads((D/(n+'_public_rank16_verified_rational_curves_20_reparam.json')).read_text())+json.loads((D/(n+'_public_rank16_verified_rational_curves_20.json')).read_text());U={}
    for z in A:U.setdefault(tuple(z['direction']),z)
    F0=[[[int(v) for v in f] for f in t] for t in R['frozen_tensor_factorization']]
    out=[];t0=time.monotonic()
    for d,z in U.items():
        Y=ambient_curve(decode(z['curves']),R['ambient_integer_embeddings']);V=edge_polys(Y,F0)
        print('direction',d,'edges valid at t=0',len(V),'elapsed',round(time.monotonic()-t0,1),flush=True)
        C,B,T=scan(V)
        print('direction',d,'complete dyadic isotopy matching cells',len(C),'unresolved',len(B),'nodes',T,flush=True)
        out.append({'direction':d,'parameter':z.get('parameter'),'edges':[[i,j,list(map(str,a)),list(map(str,b)),p] for i,j,a,b,p in V],'matching_cells':C,'unresolved':B})
    (D/(n+'_public_rank16_dyadic_isotopy_axes.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
