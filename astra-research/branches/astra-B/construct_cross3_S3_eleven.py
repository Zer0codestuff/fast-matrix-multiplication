"""S3 orbit gluing: three rational centred Waring rays and binary residual."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import product
import sys,json,time

def core(p,t):
    t=F(t);la=p+2
    if t in (-1,1):return
    al=F(p+3)/(1-t)**2/(1+t);be=-1-al*t*(1+t)
    if not be:return
    ss=F(p+6)*(1+t)/(p+3);dd=F(p)/(al*(1-t*t));a=(ss+dd)/2;b=(ss-dd)/2;c=(-1-al*t*ss)/be
    assert al*(a+t*t*b)+be*c==la and al*(b+t*t*a)+be*c==2 and al*t*ss+be*c==-1
    H=6+3*p-3*(al*(a**3+b**3)+be*c**3)
    J=6-3*(al*a*b*ss+be*c**3)
    return al,be,a,b,c,H,J

def sq(q):
    if q<0:return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    if a*a==q.numerator and b*b==q.denominator:return F(a,b)

def residual(H,J):
    if not J:return [(H,F(1),F(0)),(H,F(0),F(1))]
    if H==J:return [(H,F(1),F(1))]
    D=(H-J)*(H+3*J);d=sq(D)
    if not d:return None
    v=(H+J+d)/(2*J);w=(H+J-d)/(2*J);assert v*w==1 and v!=w
    #- elementary exact solve on x³ and x²y
    b=(J-H*w)/(v-w);a=H-b
    assert b*v*v+a*w*w==J and b*v**3+a*w**3==H
    return [(b,F(1),v),(a,F(1),w)]
def exact_archive(p,t):
    al,be,a,b,c,H,J=core(p,t);R=residual(H,J)
    if R is None:return
    T=[]
    for i in range(3):
        x=[F(1,3)]*3;y=x[:];x[i]+=F(2,3);y[0]=y[0] # overwritten below by centred coordinates
        u=[F(int(i==j),1)-F(1,3)for j in range(3)]
        T.extend([(al,[z+a/3 for z in u]+[t*z+b/3 for z in u]),(al,[t*z+b/3 for z in u]+[z+a/3 for z in u]),(be,[z+c/3 for z in u]*2)])
    T.extend((w,[v/3]*3+[z/3]*3)for w,v,z in R if w)
    for i,j,k in product(range(6),repeat=3):
        g=sum(w*x[i]*x[j]*x[k]for w,x in T)
        f=sum(int(i in (a,3+b) and j in (a,3+b) and k in (a,3+b))for a,b in product(range(3),repeat=2)if a!=b)+(p if i==j==k else 0)
        assert f==g,(p,t,i,j,k,f,g)
    return dict(p=p,t=str(t),rank=len(T),terms=[[str(w),list(map(str,f))]for w,f in T],coefficient_equations=216)
def search(P,H):
    V=sorted(set(F(a,b)for b in range(1,H+1)for a in range(-b,b+1)if gcd(a,b)==1 and F(a,b)not in (-1,1)),key=lambda t:(max(abs(t.numerator),t.denominator),abs(t),t))
    R=[];start=time.monotonic()
    for p in range(1,P+1):
        for t in V:
            C=core(p,t)
            if C is None or residual(*C[-2:])is None:continue
            J=exact_archive(p,t);R.append(J);print('FOUND',p,t,J['rank'],flush=True);break
        else:print('none',p,len(V),time.monotonic()-start,flush=True)
    Path(f'B-E35-CROSS3-S3-ELEVEN-p{P}-d{H}.json').write_text(json.dumps(R,indent=2)+'\n')
def sym():
    from sympy import symbols,factor
    p,t=symbols('p t');al=(p+3)/((1-t)**2*(1+t));be=-1-al*t*(1+t)
    s=(p+6)*(1+t)/(p+3);d=p/(al*(1-t**2));a=(s+d)/2;b=(s-d)/2;c=(-1-al*t*s)/be
    H=factor(6+3*p-3*(al*(a**3+b**3)+be*c**3));J=factor(6-3*(al*a*b*s+be*c**3));print('dif',factor(H-J));print('other',factor(H+3*J));print('disc',factor((H-J)*(H+3*J)))
if __name__=='__main__':
    if len(sys.argv)>1:search(*map(int,sys.argv[1:]))
    else:sym()
