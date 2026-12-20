"""Look for exactly three l-orbits, no mean cubic, p=0."""
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import product
from pathlib import Path
import json,time,sys
from construct_cross3_S3_nonsymmetric_eleven import sq,residual

def chart(l,K):
    la=l-1
    r=2*l*(l-(l-4)*K)/((l-4)*K*K+3*l);Y=l+K*r
    t=r-la;Z=(la*t+1)/(l-4)
    if not Z or not t:return
    for sgn in (-1,1):
        U=t*(t-1+sgn*Y)/(2*Z);h=U-la
        if not U:continue
        k=U+F(la,l-4)*U*U
        s3=-U*U/(l-4)
        assert t**3-h*t*t+k*t-s3==0
        T=h-t;D=T*T-4*s3/t;dz=sq(D)
        if dz is None or not dz:continue
        A=(t,(T+dz)/2,(T-dz)/2)
        if len(set(A))<3:continue
        R=[]
        for i,v in enumerate(A):
            j,k=(A[q]for q in range(3)if q!=i)
            n=-1+j+k+la*j*k
            if not n:break
            w=n/((v-j)*(v-k));a=(la+j+k+la*j*k)/n
            R.append((w,v,a))
        if len(R)!=3:continue
        assert all(sum(w*t**i for w,t,a in R)==(la,-1,-1,la)[i]for i in range(4))
        assert all(sum(w*t**i*a for w,t,a in R)==(la,-1,la)[i]for i in range(3))
        assert sum(w*a**3 for w,t,a in R)==la
        return U,A,R
def emit(l,K,U,A,R):
    S=[]
    for i in range(l):
        u=[F(int(i==j),1)-F(1,l)for j in range(l)]
        S.extend((w,[v+a/l for v in u]+[t*v+a/l for v in u])for w,t,a in R)
    P0={(a,a,a):l-1 for a in range(2*l)}
    for a,b in product(range(l),repeat=2):
        if a==b:continue
        d=l+b
        for g in ((a,a,d),(a,d,d)):
            for k in range(3):P0[g[k:]+g[:k]]=1
    for i,j,k in product(range(2*l),repeat=3):
        q=sum(w*x[i]*x[j]*x[k]for w,x in S);assert q==P0.get((i,j,k),0)
    return dict(l=l,slope=str(K),aggregate=str(U),three_slopes=list(map(str,A)),products=len(S),equations=(2*l)**3,terms=[(str(w),list(map(str,f)))for w,f in S])
def run(L,H):
    V=sorted(set(F(a,b)for b in range(1,H+1)for a in range(-2*H,2*H+1)if gcd(a,b)==1),key=lambda q:(max(abs(q.numerator),q.denominator),abs(q),q));U=[];t0=time.monotonic()
    for l in range(5,L+1):
        for v in V:
            r=chart(l,v)
            if r is not None:
                q=emit(l,v,*r);U.append(q);print('FOUND',l,v,q['three_slopes'],flush=True);break
        else:print('none',l,len(V),time.monotonic()-t0,flush=True)
        Path(f'B-E35-CROWN-UNWEIGHTED-EXACT-3l-l{L}-d{H}.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
