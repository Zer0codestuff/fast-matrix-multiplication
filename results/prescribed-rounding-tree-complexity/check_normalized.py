from fractions import Fraction as F
from itertools import product
from collections import Counter
import json,random
cnt=Counter()
def pw(e):return F(2**e) if e>=0 else F(1,2**(-e))
def rnd(x,p):
    x=F(x)
    if x==0:return x
    assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<pw(e):e-=1
    s=pw(e-p+1);q=x/s;a,b=divmod(q.numerator,q.denominator)
    return s*(a+(2*b>q.denominator or (2*b==q.denominator and a%2)))
def residue(v,r,m):
    v=F(v);return r+m*(-((r-v)//m))
def chart(p,fused):
    M=2**(p-1);L=M+2;D=pw(-p-4)
    if p==8:
        if fused:a,b,u,h,c=([11,19],[17,25],5,4,23)
        else:a,b,u,h,c=([9,17],[15,23],7,4,23)
    else:
        if fused:
            a=[residue(F(M,9),3,8),residue(F(3*M,16),3,8)]
            b=[9,17];u=residue(F(17*M,200),1,4);c=15
        else:
            a=[residue(F(M,9),7,8),residue(F(3*M,17),7,8)]
            b=[9,17];u=residue(F(113*M,1000),1,4);c=13
        h=(a[1]-a[0])//2
    pairs=[(0,0),(1,0),(0,1),(1,1)]
    raw=[a[x]*b[y] for x,y in pairs]
    J=[(L+v-1)//2 for v in raw]
    C2=[(u+h*x)*(c-8*y) for x,y in pairs]
    assert all(v<2*M for v in C2) or fused
    K=[(j+v-1)//2 for j,v in zip(J,C2)]
    assert all(M<=k<=2*M-3 and k%2==0 for k in K)
    H=(K[1]-K[0])//2
    assert H%2==0 and K[3]==K[1]+K[2]-K[0]
    slots=[(a,b),([u,u+h],[c,c-8]),([1,1],[2*L+1-K[0],2*L+1-K[2]]),([L+1,L+1-H],[1,1])]
    scales=[32*D,32*D,F(1),D]
    return L,D,slots,scales,[M-1,F(2*M-1,2),M+5]
def enc(p,mode,x,y):
    L,D,slots,scales,_=chart(p,mode)
    return [(F(a[x])*s,F(b[y])*D/s) for (a,b),s in zip(slots,scales)]
def normal(v,p):
    mn={8:-126,11:-14,24:-126,53:-1022,113:-16382}.get(p,-p-15)
    assert pw(mn)<=v<=1 and rnd(v,p)==v,(v,p)
    cnt['normal_checks']+=1
def run(s,terms,p,fused):
    for a,b in terms:
        for v in a,b:normal(v,p)
        c=a*b if fused else rnd(a*b,p)
        if not fused:normal(c,p)
        s=rnd((s+c)/2,p);normal(s,p)
        cnt['actual_rounding_pairs']+=1
    return s
def exact(s,terms):
    for a,b in terms:s=(s+a*b)/2
    return s
for p,mode in product([8]+list(range(11,114)),range(2)):
    L,D,_,_,gs=chart(p,mode)
    for x,y,z in product(range(2),range(2),range(3)):
        terms=enc(p,mode,x,y)
        s=run((L+z)*D,terms,p,mode)
        assert s==(L+(2 if x*y and z==1 else z))*D,(p,mode,x,y,z,s)
        assert exact((L+z)*D,terms)==(L+F(z+15,16))*D
        cnt['state_and_exact_mean_cases']+=1
    for z in range(3):
        s=run((L+z)*D,[(g*D,F(1)) for g in gs],p,mode)
        assert s==(L+(z==2))*D
        cnt['delimiter_cases']+=1
rng=random.Random(274165)
for p,mode in product((8,11,24,53,113),range(2)):
    L,D,_,_,gs=chart(p,mode)
    for n,d in ((1,1),(3,2),(4,5),(5,9)):
        for trial in range(2):
            X,Y,Z=[[[rng.randrange(2) for l in range(d)] for i in range(n)] for _ in range(3)]
            ref=(L+1)*D
            for t in range(n):
                for l in range(d):ref=L*D+(ref-L*D)/16+15*D/16
                ref=exact(ref,[(g*D,F(1)) for g in gs])
            for i,j in product(range(n),repeat=2):
                terms=[]
                for t in range(n):
                    for l in range(d):terms+=enc(p,mode,X[i][l]*Z[t][l],Y[j][l])
                    terms += [(g*D,F(1)) for g in gs]
                s=run((L+1)*D,terms,p,mode)
                ok=any(not any(X[i][l]*Y[j][l]*Z[t][l] for l in range(d)) for t in range(n))
                assert s==(L+(not ok))*D
                assert exact((L+1)*D,terms)==ref
                cnt['three_ov_cells_and_known_exact_mean']+=1
print(json.dumps(dict(sorted(cnt.items())),indent=2))

