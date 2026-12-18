#!/usr/bin/env python3
'''Certified Q2 valuation intervals on rational rank16 families; exact Q points for any improvement.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,sys,math
from residual_public_rank16_verify_rational_curves import trim,mul,div,gcd,lcm,quo,evaluate,score
D=Path(__file__).resolve().parent
INF=10**9

def v2(x):
    if not x:return INF
    n=abs(x.numerator);d=x.denominator
    return (n&-n).bit_length()-(d&-d).bit_length()

def reciprocal(a,b):
    if not a:return a,b
    e=len(b)-len(a);a=tuple(reversed(a));b=tuple(reversed(b))
    if e>=0:a=(F(0),)*e+a
    else:b=(F(0),)*(-e)+b
    g=gcd(a,b);return quo(a,g),quo(b,g)

def normalize(Z,rc):
    R=[]
    for t in Z:
        Y=[];S=(F(1),);D0=(F(1),)
        for f in t:
            if rc:f=[reciprocal(a,b) for a,b in f]
            L=(F(1),)
            for a,b in f:
                g=gcd(L,b);L=mul(quo(L,g),b)
            U=[mul(a,quo(L,b)) for a,b in f];h=()
            for u in U:h=gcd(h,u)
            assert h
            Y.append([quo(u,h) if u else () for u in U]);S=mul(S,h);D0=mul(D0,L)
        g=gcd(S,D0);R.append((quo(S,g),quo(D0,g),Y))
    return R

def range_P(P,r,k):
    if not P:return INF,INF
    V=[]
    for j in range(len(P)):
        v=sum(P[i]*math.comb(i,j)*(r**(i-j)) for i in range(j,len(P)))
        V.append(v2(v)+j*k if v else INF)
    t=min(V[1:],default=INF)
    return min(V), V[0] if V[0]<t or t==INF else INF

def range_term(T,r,k):
    p,q,U=T;lo,hi=range_P(p,r,k);a,b=range_P(q,r,k);lo-=b;hi-=a
    for V in U:
        W=[range_P(P,r,k) for P in V];lo+=min(x for x,y in W);hi+=min(y for x,y in W)
    return lo,hi

def try_exact(Z,t):
    W=evaluate(Z,t)
    return (score(W),W) if W else (None,None)

def main(n,o,suffix):
    J=json.loads((D/(n+'_public_rank16_verified_rational_curves_'+str(o)+suffix+'.json')).read_text());out=[];test=set()
    M=16
    Q=list(map(F,json.loads((D/(n+'_residual_8cube.json')).read_text())['residual']))
    for jj,t in enumerate(J):
        d=tuple(t['direction'])
        if d in test:continue
        test.add(d);Z=[[[tuple(tuple(map(F,p)) for p in R) for R in f] for f in U] for U in t['curves']]
        ref=t['best'][0];best=tuple(ref[1]);out0=ref;pend=[];final=[];nodes=0
        for rc in (0,1):
            NR=normalize(Z,rc);R=[(0,rc)]
            while R:
                r,k=R.pop();nodes+=1
                C=[range_term(v,r,k) for v in NR];U=[max(-hi,0) for lo,hi in C]
                LB=(sum(x>0 for x in U),max(U),sum(U))
                if LB>=best[1:4]:final.append([rc,r,k,LB]);continue
                for x in (r,r+(1<<k)):
                    if rc and x==0:continue
                    t0=F(1,x) if rc else F(x)
                    sc,Y=try_exact(Z,t0)
                    if sc and sc<best:
                        best=sc;out0=[str(t0),sc,Y];print('IMPROVED exact specialization',d,out0[0],sc,flush=True)
                if k>=M:pend.append([rc,r,k,LB]);continue
                R.append((r,k+1));R.append((r+(1<<k),k+1))
        def at_infty(Z):
            Y=[[[reciprocal(a,b) for a,b in f] for f in v] for v in Z]
            s,W=try_exact(Y,F(0));return s,W
        v,W=at_infty(Z)
        if v and v<best:best=v;out0=['infinity',v,W];print('IMPROVED at infinity',d,v,flush=True)
        W=out0[2];G=[(F(q),tuple(A)) for q,A in W]
        assert [sum(q*A[i]*B[j]*C[k] for q,(A,B,C) in G) for i,j,k in product(range(8),repeat=3)]==Q
        print('direction',d,'best',best,'residue classes',len(final),'unresolved',len(pend),'nodes',nodes,flush=True)
        out.append({'direction':d,'parameter':t.get('parameter'),'best':out0,'closed_residue_classes':final,'pending':pend,'tested_nodes':nodes})
    (D/(n+'_public_rank16_dyadic_curves_'+str(o)+suffix+'.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 16,sys.argv[3] if len(sys.argv)>3 else '_reparam')
