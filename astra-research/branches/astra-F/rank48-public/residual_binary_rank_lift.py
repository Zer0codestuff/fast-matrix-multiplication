#!/usr/bin/env python3
"""Exact linear 2-adic obstruction and deterministic Hensel lift for verified binary residual schemes."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,sys,random,time
from math import gcd,isqrt
from fractions import Fraction as F
D=Path(__file__).resolve().parent
def bits(n):
    while n:
        x=n&-n;yield x.bit_length()-1;n^=x
def make_terms(X):
    return [[[int(x>>i&1) for i in range(8)] for x in k] for k in X]
def evaluate(X):
    R=[0]*512
    for A,B,C in X:
        for i,j,k in product(range(8),repeat=3):
            R[64*i+8*j+k]+=A[i]*B[j]*C[k]
    return R
def jacobi(X):
    J=[]
    for T in X:
        for m in range(3):
            for i in range(8):
                A,B,C=[f if j!=m else 1<<i for j,f in enumerate(T)]
                J.append(sum(1<<(64*a+8*b+c) for a,b,c in product(bits(A),bits(B),bits(C))))
    return J
def elim(J):
    P={};K=[]
    for i,x in enumerate(J):
        r=1<<i
        while x:
            k=x.bit_length()-1
            if k not in P:P[k]=(x,r);break
            y,w=P[k];x^=y;r^=w
        else:K.append(r)
    return P,K
def push(P,x):
    r=0
    for k in sorted(P,reverse=True):
        if x>>k&1:
            y,w=P[k];x^=y;r^=w
    return x,r
def adjust(X,k,d):
    Y=[[f.copy() for f in r] for r in X]
    for i in bits(k):
        t=i//24;m=i//8%3;q=i%8
        Y[t][m][q]+=d
    return Y
def verify(X,Y):
    V=evaluate(X)
    return sum(a!=b for a,b in zip(V,Y))
def obstruction(P,X,Y,d):
    A=evaluate(X)
    assert all((y-a)%d==0 for y,a in zip(Y,A))
    e=sum((((y-a)//d)&1)<<i for i,(y,a) in enumerate(zip(Y,A)))
    s,x=push(P,e)
    return s,x,e
def ratrec(a,m):
    r0,r1=m,a%m;s0,s1=0,1;b=isqrt(m//2)
    if not r1:return F(0)
    while abs(r1)>b:
        q=r0//r1;r0,r1=r1,r0-q*r1;s0,s1=s1,s0-q*s1
    if not s1 or abs(s1)>b or gcd(r1,s1)!=1 or (a*s1-r1)%m:return None
    return F(r1,s1)
def rats(X,d):
    A=[[[ratrec(a,d) for a in f] for f in t] for t in X]
    return None if any(a is None for t in A for f in t for a in f) else A
def lift(name,R,maxd=19):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());Y=D0['residual']
    X=R['masks'];T=make_terms(X);J=jacobi(X);P,K=elim(J)
    state={'rank_scheme':len(X),'jacobian_rank_mod2':len(P),'nullity':len(K),'lifts':[]}
    for k in range(1,maxd):
        s,x,e=obstruction(P,T,Y,1<<k)
        state['lifts'].append({'to_modulus':1<<(k+1),'syndrome_weight':s.bit_count(),'syndrome':hex(s),'carry_weight':e.bit_count()})
        if k<16 or k%8==0 or s:print('rank',len(X),'Jac',len(P),'to 2^',k+1,'obstruction weight',s.bit_count(),'carry',e.bit_count(),flush=True)
        if s:break
        T=adjust(T,x,1<<k)
        d=1<<(k+1)
        T=[[[((a+d//2)%d)-d//2 for a in f] for f in t] for t in T]
        if not verify(T,Y):
            state['integer_rank_'+str(len(X))]=T
            print('VERIFIED integer tensor equations, residual rank',len(X),flush=True);break
        if k>=13 and (k%4==1 or k+1==maxd):
            A=rats(T,d)
            if A:
                violations=verify(A,Y)
                print('reconstructed exact test at bits',k+1,'violations',violations,flush=True)
                if not violations:
                    print('VERIFIED rational tensor equations, residual rank',len(X),flush=True)
                    state['rational_rank_'+str(len(X))]=[[[str(a) for a in f] for f in t] for t in A]
                    break
    state['terminal_centered_factors']=T
    state['terminal_test_modulus']=state['lifts'][-1]['to_modulus'] if not state['lifts'][-1]['syndrome_weight'] else state['lifts'][-1]['to_modulus']//2
    return state
if __name__=='__main__':
    p=Path(sys.argv[2]);R=json.loads(p.read_text())
    O=lift(sys.argv[1],R,int(sys.argv[3]) if len(sys.argv)>3 else 16)
    p.with_name(p.stem+'_lift.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
