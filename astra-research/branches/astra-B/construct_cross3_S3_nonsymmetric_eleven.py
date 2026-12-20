"""One fixed u-line and two distinct rational centred rays: exact 9+2 scout."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import product
import sys,json,time

def core(p,h):
    la=p+2
    if h in (0,1):return
    k=1+F(p+3)/(h-1)
    if not k or h==k:return
    al=(k-1)/(h*(h-k));be=(h-1)/(k*(k-h));ga=la-al-be
    if not ga:return
    a,b=(k+2)/(k-1),(k+la)/(k-1);c,d=(h+2)/(h-1),(h+la)/(h-1)
    e,f=(la-al*a-be*c)/ga,(2-al*b-be*d)/ga
    R=[(ga,0,e,f),(al,h,a,b),(be,k,c,d)]
    assert sum(w*s for w,t,s,o in R)==la and sum(w*o for w,t,s,o in R)==2
    assert sum(w*t*s for w,t,s,o in R)==sum(w*t*o for w,t,s,o in R)==-1
    assert sum(w*t*t*s for w,t,s,o in R)==2 and sum(w*t*t*o for w,t,s,o in R)==la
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
    V=sorted(set(F(a,b)for b in range(1,H+1)for a in range(-H,H+1)if gcd(a,b)==1 and F(a,b)not in (0,1)),key=lambda t:(max(abs(t.numerator),t.denominator),abs(t),t))
    R=[];start=time.monotonic()
    for p in range(1,P+1):
        for t in V:
            C=core(p,t)
            if C is None or residual(C[1])is None:continue
            J=exact_archive(p,t);R.append(J);print('FOUND',p,t,J['rank'],flush=True);break
        else:print('none',p,len(V),time.monotonic()-start,flush=True)
        Path(f'B-E35-CROSS3-S3-ONEFIXED-ELEVEN-p{P}-d{H}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':search(*map(int,sys.argv[1:]))
