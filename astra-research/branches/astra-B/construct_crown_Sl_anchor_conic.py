"""Uniform weighted crown 3l+2 construction when a rational conic point is supplied."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import gcd,isqrt
from construct_cross3_S3_nonsymmetric_eleven import residual,sq
import sys,json,time

def core(l,p,z):
    L=l-1;la=p+L;s=F(la-1)*(z-1)/2
    T=(F(-1,la),s,-la+1-s)
    if len(set(T))!=3:return
    R=[]
    for i,t in enumerate(T):
        j,k=(T[v]for v in range(3)if v!=i)
        n=-1+j+k+la*j*k
        if not n:return
        w=n/((t-j)*(t-k));a=(L+j+k+la*j*k)/n;b=(la+j+k+L*j*k)/n
        R.append((w,t,a,b))
    assert all(sum(w*t**i for w,t,a,b in R)==(la,-1,-1,la)[i]for i in range(4))
    assert all(sum(w*t**i*a for w,t,a,b in R)==(la,-1,L)[i]for i in range(3))
    assert all(sum(w*t**i*b for w,t,a,b in R)==(L,-1,la)[i]for i in range(3))
    H=tuple(l*(L+(p if i in (0,3)else 0)-sum(w*a**(3-i)*b**i for w,t,a,b in R))for i in range(4))
    return R,H
def expr(l,p):
    K=(l-3)*p*p+(2*l*l-8*l+3)*p+l*(l-1)*(l-4)
    return p*(K-4*l-3*p),-p*K
def explicit(l,p,z):
    K,Q=expr(l,p)
    y=sq(K+Q*z*z)
    if y is None:return
    C=core(l,p,z)
    if C is None:return
    R,T=C;U=residual(T)
    if U is None:return
    assert (T[1]*T[2]-T[0]*T[3])**2-4*(T[1]*T[3]-T[2]**2)*(T[0]*T[2]-T[1]**2)>0
    S=[]
    for i in range(l):
        u=[F(int(i==j),1)-F(1,l)for j in range(l)]
        S.extend((w,[v+a/l for v in u]+[t*v+b/l for v in u])for w,t,a,b in R)
    S.extend((w,[a/l]*l+[b/l]*l)for w,a,b in U if w)
    P0={(a,a,a):l-1+p for a in range(2*l)}
    for a,b in product(range(l),repeat=2):
        if a==b:continue
        d=l+b
        for g in ((a,a,d),(a,d,d)):
            for k in range(3):P0[g[k:]+g[:k]]=1
    for i,j,k in product(range(2*l),repeat=3):
        q=sum(w*x[i]*x[j]*x[k]for w,x in S)
        assert q==P0.get((i,j,k),0),(l,p,z,i,j,k,q)
    return dict(l=l,p=p,z=str(z),conic_y=str(y),rank=len(S),equations=(2*l)**3,terms=[(str(w),list(map(str,f)))for w,f in S],means_glue=list(map(str,T)))
def candidates(l,p,H):
    K,Q=expr(l,p)
    y0=sq(F(K))
    if y0:
        # line through (0,y0), second conic point
        for t in (F(1),F(2),F(3),F(1,2),F(2,3),F(7),F(3,2)):
            if Q!=t*t:yield F(2*y0*t,Q-t*t)
    y0=sq(F(Q))
    if y0 and Q>0 and K<0:
        for u in range(max(1,isqrt(-K)-5),isqrt(-K)+8):yield (u-F(K,u))/(2*y0)
    if max(K,Q)<=0:return
    for b in range(1,H+1):
        for a in range(1,2*H+1):
            if gcd(a,b)>1:continue
            y=K*b*b+Q*a*a
            if y>=0 and isqrt(y)**2==y:yield F(a,b)

def run(L,P,H):
    U=[];start=time.monotonic()
    for l in range(3,L+1):
        for p in range(1,P+1):
            for z in candidates(l,p,H):
                R=explicit(l,p,z)
                if R is None:continue
                U.append(R);print('FOUND',l,p,z,R['rank'],flush=True);break
        print('done',l,len(U),time.monotonic()-start,flush=True)
        Path(f'B-E35-CROWN-ARBITRARY-Sl-CONIC-l{L}-p{P}-d{H}.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
