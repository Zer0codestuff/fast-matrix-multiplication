#!/usr/bin/env python3
"""Non-diagonal physical changes on the printed B,C pairs BEFORE mod p, then discard A and refit exactly."""
from F772_bad_prime_fixed_pair_GRASSMANN_repair import *
from random import Random
import sys

rkeys=[11,12,21,22,31,32,41,42]
ckeys=[11,12,21,22]
wb=dict(zip(rkeys,[2,4,2,4,-1,1,0,2]));wc=dict(zip(ckeys,[0,-2,0,-2]));wa={i:[-2,-2,1,0][i%10-1] for i in rkeys+ckeys+[13,14,23,24]}
W=[[(b,c) for b,c in product(rkeys,ckeys) if wb[b]+wc[c]<=g] for g in (-1,0,2)]
jtargets=[[i for i in [12,13,14,21,22,23,24] if -wa[i]==g] for g in (-1,0,2)]
A0=[ [{i:v for (i,e),v in A.items()} for A in t[1:]] for t in X11]
def add(w,k,c,p):
 a=(w.get(k,0)+c)%p
 if a:w[k]=a
 else:w.pop(k,None)
def reduce(cols,p):
 D={}
 for j,c in enumerate(cols):
    W=c.copy();Q={j:1}
    while W:
        k=min(W);v=W[k]
        if k not in D:
            iv=pow(v,-1,p);D[k]=({i:b*iv%p for i,b in W.items()},{i:b*iv%p for i,b in Q.items()});break
        U,V=D[k]
        for i,b in U.items():add(W,i,-v*b,p)
        for i,b in V.items():add(Q,i,-v*b,p)
 return D
def solve(D,w,p):
 W=w.copy();s={}
 while W:
    i=min(W);v=W[i]
    if i not in D:return None
    U,V=D[i]
    for j,b in U.items():add(W,j,-v*b,p)
    for j,b in V.items():add(s,j,v*b,p)
 return s
def check(Y,p,short=False):
 A={};fail=[]
 for ij,keys in enumerate(W):
    cols=[{(b,c):z for b,c in keys if (z:=B.get(b,0)*C.get(c,0)%p)}for B,C in Y]
    D=reduce(cols,p)
    for i in jtargets[ij]:
        x=i//10;y=i%10
        w={(y*10+j,x*10+j):1 for j in (1,2)}
        z=solve(D,w,p)
        if z is None:
            fail.append(i)
            if short:return A,fail
        else:A[i]=z
 return A,fail
def tape(A,Y,p):
 out=[]
 for j,(B,C) in enumerate(Y):
    u={(i,wa[i]):d[j] for i,d in A.items() if j in d}
    out.append([u,{(i,wb[i]):x for i,x in B.items()},{(i,wc[i]):x for i,x in C.items()}])
 assert R.S.brent(out,p)=={(i,(i%10)*10+j,(i//10)*10+j,0):1 for i in A for j in (1,2)}
 return [[[i,e,v]for (i,e),v in F.items()]for t in out for F in t]
def gauge(Y,ops,p):
 Z=[[B.copy(),C.copy()] for B,C in Y]
 for t,a,b,q in ops:
    # B rows, C rows, common column inverse shear, or diagonal.
    for B,C in Z:
        if t==0:
            for j in (1,2):B[10*a+j]=B.get(10*a+j,0)+q*B.get(10*b+j,0)
        elif t==1:
            for j in (1,2):C[10*a+j]=C.get(10*a+j,0)+q*C.get(10*b+j,0)
        elif t==2:
            for j in range(1,5):B[10*j+a]=B.get(10*j+a,0)+q*B.get(10*j+b,0)
            for i in (1,2):C[10*i+b]=C.get(10*i+b,0)-q*C.get(10*i+a,0)
        elif t==3:
            for j in (1,2):B[10*a+j]=B.get(10*a+j,0)*q
        elif t==4:
            for j in (1,2):C[10*a+j]=C.get(10*a+j,0)*q
        elif t==5:
            for j in range(1,5):B[10*j+a]=B.get(10*j+a,0)*q
            for i in (1,2):C[10*i+a]=C.get(10*i+a,0)/q
 out=[]
 for t in Z:
    row=[]
    for F in t:
        V={i:v for i,v in F.items() if v}
        m=min(vp(v,p) for v in V.values())
        r={}
        for i,v in V.items():
            if vp(v,p)==m:
                u=v/Fraction(p)**m
                r[i]=u.numerator*pow(u.denominator,-1,p)%p
        row.append(r)
    out.append(row)
 return out
def main(p,trials):
    r=Random(311);ls=[]
    vals=[Fraction(v)*Fraction(p)**e for e in(-2,-1,0,1,2)for v in(1,-1,2,-2)]
    vv=[Fraction(p)**e for e in(-3,-2,-1,1,2,3)]
    for a,b in product(range(1,5),repeat=2):
        if a!=b and a!=1:
            for q in vals:ls.append((0,a,b,q))
    for q in vals:
        ls.append((1,2,1,q))
        for a,b in ((1,2),(2,1)):ls.append((2,a,b,q))
    for q in vv:
        for i in range(1,5):ls.append((3,i,0,q))
        for i in (1,2):
            for t in (4,5):ls.append((t,i,0,q))
    tries=0;best=8;seed=[];seen=set()
    def opts():
        yield ()
        for x in ls:yield (x,)
        for i in range(trials):
            yield tuple(r.choice(ls) for j in range(r.randrange(2,7)))
    for ops in opts():
        Y=gauge(A0,ops,p);key=tuple(tuple(tuple(sorted(f.items())) for f in t)for t in Y)
        if key in seen:continue
        seen.add(key);tries+=1
        A,fail=check(Y,p)
        if len(fail)<best:
            best=len(fail);seed=(ops,fail)
        if not fail:
            return dict(p=p,tries=tries,ops=str(ops),terms=11,tape=tape(A,Y,p))
    return dict(p=p,tries=tries,best=best,seed=str(seed),terms=None)
if __name__=='__main__':print(json.dumps(main(int(sys.argv[1]),int(sys.argv[2]))),flush=True)
