from math import comb,ceil
from fractions import Fraction
def ker(k,d,j):
    n=d-2*k+1;r=j-k
    return comb(2*k,k-1)*comb(n,r) if 0<=r<=n else 0
def cap(k,d,p):
    return Fraction(min(k*comb(d,p)-ker(k,d,p),k*comb(d,p+1)-ker(k,d,d-1-p)),comb(d-1,p))
out={}
for k in range(2,9):
    q=2*k-1
    ratios=[(cap(k,d,p),d,p)for d in range(1,k*k+1) for p in range(d)]
    assert max(ratios)==(Fraction(q),q,k-1)
    if k not in (6,8):continue
    t={6:270,8:3458}[k]
    h,d,p=max(s for s in ratios if s[1:]!=(q,k-1))
    gap=q*t-ceil(h*t)
    assert gap=={6:48,8:37}[k]
    assert t>=comb(2*k-2,k-1)
    assert ceil(Fraction(q*t*k*(k-1),k*(k-1)+1))+k*k-1<q*t
    assert k*t+k*k+k-1<q*t
    out[k]=dict(t=t,pure=q*t,unbalanced=str(h),argmax=[d,p],unbalanced_rounded=ceil(h*t),gap=gap)
print(out)
