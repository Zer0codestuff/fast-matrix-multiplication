"""Find rational 3l+2 palettes away from the single anchor-conic chart."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from math import gcd,isqrt
from construct_cross3_S3_nonsymmetric_eleven import residual
import json,time,sys

def core(l,p,x,y):
    la=l-1+p;n=-1+x+y+la*x*y
    if not n:return None
    t=F(la+x+y-x*y,n)
    if t in (x,y):return None
    T=(x,y,t);R=[]
    for i,t in enumerate(T):
        j,k=(T[v]for v in range(3)if v!=i)
        n=-1+j+k+la*j*k
        if not n:return None
        w=F(n,(t-j)*(t-k));a=F(l-1+j+k+la*j*k,n);b=F(la+j+k+(l-1)*j*k,n)
        R.append((w,t,a,b))
    H=tuple(l*(l-1+(p if i in (0,3)else 0)-sum(w*a**(3-i)*b**i for w,t,a,b in R))for i in range(4))
    return R,H
def emit(l,p,R,H,S,x,y):
    V=[]
    for i in range(l):
        u=[F(int(i==j),1)-F(1,l)for j in range(l)]
        V.extend((w,[v+a/l for v in u]+[t*v+b/l for v in u])for w,t,a,b in R)
    V.extend((w,[a/l]*l+[b/l]*l)for w,a,b in S if w)
    P0={(a,a,a):l-1+p for a in range(2*l)}
    for a,b in product(range(l),repeat=2):
        if a==b:continue
        d=l+b
        for g in ((a,a,d),(a,d,d)):
            for k in range(3):P0[g[k:]+g[:k]]=1
    for i,j,k in product(range(2*l),repeat=3):
        q=sum(w*x[i]*x[j]*x[k]for w,x in V);assert q==P0.get((i,j,k),0)
    return dict(l=l,p=p,anchor=[str(x),str(y)],products=len(V),coeff_checks=(2*l)**3,residual=list(map(str,H)),terms=[(str(w),list(map(str,f)))for w,f in V])
def run(H):
    T=sorted(set(F(a,b)for b in range(1,H+1)for a in range(-2*H,2*H+1)if gcd(a,b)==1),key=lambda q:(max(abs(q.numerator),q.denominator),abs(q),q));O=[];tm=time.monotonic()
    for l,p in [(5,1),(6,1),(8,1),(9,1),(5,2),(6,2),(8,2),(9,2),(5,4),(6,3),(7,2),(12,1)]:
        Q=None
        for x,y in combinations(T,2):
            R=core(l,p,x,y)
            if R is None:continue
            K=residual(R[1])
            if K is None:continue
            Q=emit(l,p,*R,K,x,y);O.append(Q)
            print('FOUND',l,p,str(x),str(y),Q['products'],time.monotonic()-tm,flush=True);break
        else:print('no',l,p,len(T),time.monotonic()-tm,flush=True)
        Path(f'B-E35-CROWN-WEIGHTED-RATIONAL-RANK3l-PLUS2-d{H}.json').write_text(json.dumps(O,separators=(',',':'))+chr(10))
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 12)
