"""One fixed u-line and two distinct rational centred rays: exact 9+2 scout."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import product
import sys,json,time

def core(p,Q):
    h,k=map(F,Q);la=p+2
    z=h+k+la*h*k-1
    if not z:return
    q=(la+h+k-h*k)/z;L=(h,k,q)
    if len(set(L))!=3:return
    R=[]
    for i,t in enumerate(L):
        j,k=(L[v]for v in range(3)if v!=i)
        n=-1+j+k+la*j*k
        if not n:return
        w=n/((t-j)*(t-k))
        a=(2+j+k+la*j*k)/n;b=(la+j+k+2*j*k)/n
        R.append((w,t,a,b))
    # Exact first-, second- and third-degree centred conditions.
    assert all(sum(w*t**i for w,t,a,b in R)==(la,-1,-1,la)[i]for i in range(4))
    H=tuple(6+(3*p if i in (0,3)else 0)-3*sum(w*s**(3-i)*o**i for w,t,s,o in R)for i in range(4))
    return R,H
def sq(q):
    if q<0:return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    if a*a==q.numerator and b*b==q.denominator:return F(a,b)

def residual(H):
    A,B,C,D=H
    if not B and not C:return [(A,F(1),F(0)),(D,F(0),F(1))]
    a,b,c=B*D-C*C,B*C-A*D,A*C-B*B
    if not (a or b or c):
        if not A:return None
        return [(A,F(1),B/A)]
    if not c:
        if not b:return None
        t=-a/b;w=A;t0=D-w*t**3
        assert w*t==B and w*t*t==C
        return [(w,F(1),t),(t0,F(0),F(1))]
    d=sq(b*b-4*a*c)
    if not d:return None
    v=(-b+d)/(2*c);w=(-b-d)/(2*c)
    y=(B-A*w)/(v-w);x=A-y
    assert y*v*v+x*w*w==C and y*v**3+x*w**3==D
    return [(y,F(1),v),(x,F(1),w)]
def exact_archive(p,t):
    X,H=core(p,t);R=residual(H)
    if R is None:return
    T=[]
    for i in range(3):
        u=[F(int(i==j),1)-F(1,3)for j in range(3)]
        T.extend((w,[z+a/3 for z in u]+[t*z+b/3 for z in u])for w,t,a,b in X)
    T.extend((w,[v/3]*3+[z/3]*3)for w,v,z in R if w)
    for i,j,k in product(range(6),repeat=3):
        g=sum(w*x[i]*x[j]*x[k]for w,x in T)
        f=sum(int(i in (a,3+b) and j in (a,3+b) and k in (a,3+b))for a,b in product(range(3),repeat=2)if a!=b)+(p if i==j==k else 0)
        assert f==g,(p,t,i,j,k,f,g)
    return dict(p=p,t=str(t),rank=len(T),terms=[[str(w),list(map(str,f))]for w,f in T],coefficient_equations=216)
def search(P,H):
    V=sorted(set(F(a,b)for b in range(1,H+1)for a in range(-2*H,2*H+1)if gcd(a,b)==1),key=lambda t:(max(abs(t.numerator),t.denominator),abs(t),t))
    from itertools import combinations as cp
    S=list(cp(V,2));S.sort(key=lambda t:(max(max(abs(x.numerator),x.denominator)for x in t),sum(abs(x)for x in t),t))
    R=[];start=time.monotonic()
    for p in range(1,P+1):
        for t in S:
            C=core(p,t)
            if C is None or residual(C[1])is None:continue
            J=exact_archive(p,t);R.append(J);print('FOUND',p,t,J['rank'],flush=True);break
        else:print('none',p,len(S),time.monotonic()-start,flush=True)
        Path(f'B-E35-CROSS3-S3-TWOFREE-ELEVEN-p{P}-d{H}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':search(*map(int,sys.argv[1:]))
