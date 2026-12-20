"""Non-equivariant rational unweighted crown palettes: cancel only aggregate mean cubic."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations,combinations_with_replacement
from math import gcd
import json,time,sys

def pal(l,j,k):
    lam=l-1;n=-1+j+k+lam*j*k
    if not n:return None
    t=F(lam+j+k-j*k,n)
    if t in (j,k):return None
    q=(j,k,t);R=[]
    for i,x in enumerate(q):
        y,z=(q[i0]for i0 in range(3)if i0!=i)
        n=-1+y+z+lam*y*z
        if not n:return None
        a=F(lam+y+z+lam*y*z,n);w=F(n,(x-y)*(x-z))
        R.append((w,F(1),x,a))
    d=sum(w*a**3 for w,x,y,a in R)-lam
    return d,R
def emit(l,G):
    lam=l-1;H=[];V=[]
    for i,(delta,P) in enumerate(G):
        U=[F(int(i==j),1)-F(1,l)for j in range(l)]
        assert all(sum(w*x**(3-j)*y**j for w,x,y,a in P)==(lam,-1,-1,lam)[j]for j in range(4))
        assert all(sum(w*x**(2-j)*y**j*a for w,x,y,a in P)==(lam,-1,lam)[j]for j in range(3))
        assert sum(w*a**3 for w,x,y,a in P)-lam==delta
        H.extend((w,[x*v+a/l for v in U]+[y*v+a/l for v in U])for w,x,y,a in P)
        V.append(dict(delta=str(delta),palette=[[str(w)for w in Q]for Q in P]))
    Y={(i,i,i):l-1 for i in range(2*l)}
    for a,b in product(range(l),repeat=2):
        if a==b:continue
        d=l+b
        for g in ((a,a,d),(a,d,d)):
            for k in range(3):Y[g[k:]+g[:k]]=1
    for i,j,k in product(range(2*l),repeat=3):
        q=sum(w*x[i]*x[j]*x[k]for w,x in H);assert q==Y.get((i,j,k),0)
    return dict(l=l,products=len(H),checks=(2*l)**3,palettes=V,terms=[(str(w),list(map(str,f)))for w,f in H])
def build(l,H):
    V=sorted(set(F(a,b)for b in range(1,H+1)for a in range(-H,H+1)if gcd(a,b)==1))
    J={F(l):[(F(l),F(1),F(0),F(1)),(F(-1),F(1),F(1),F(1)),(F(l),F(0),F(1),F(1))]}
    for j,k in combinations(V,2):
        U=pal(l,j,k)
        if U:J.setdefault(*U)
    for k in V:
        for j in (F(0),F(-1,l-1)):
            if j==k:continue
            R=pal(l,j,k)
            if R:J.setdefault(*R)
    return J
def work(l,J):
    for n in range(1,l):
        for v in J:
            w=-n*v/(l-n)
            if w in J:return [(v,J[v])]*n+[(w,J[w])]*(l-n)
    # First try three palettes with small coefficient sizes/values.
    V=sorted(J,key=lambda z:(max(abs(z.numerator),z.denominator),abs(z),z))
    base=V[:800]
    for n in range(1,l-1):
        for m in range(1,l-n):
            q=l-n-m
            for v in base:
                for w in base:
                    z=-(n*v+m*w)/q
                    if z in J:return [(v,J[v])]*n+[(w,J[w])]*m+[(z,J[z])]*q
    return None
def run(L,H):
    R=[];tt=time.monotonic()
    for l in range(5,L+1):
        J=build(l,H);print(l,'distinct delta',len(J),sum(x<0 for x in J),time.monotonic()-tt,flush=True)
        Q=work(l,J)
        if Q:
            W=emit(l,Q);R.append(W);print('FOUND',l,[str(x)for x,R in Q],time.monotonic()-tt,flush=True)
        Path(f'B-E35-CROWN-UNWEIGHTED-MIXED-RANK3l-l{L}-d{H}.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
