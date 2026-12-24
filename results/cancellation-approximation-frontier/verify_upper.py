from fractions import Fraction as F
import random,json
from math import ceil
rng=random.Random(74187)
counts=dict(soft_ratio_identities=0,grid_margin_controls=0,soft_bit_intervals=0,packed_coefficients=0,decoded_intervals=0,relative_accuracy_cells=0,parameter_ledgers=0)
def ceil_log2(q):
    q=F(q)
    if q<=1:return 0
    return (ceil(q)-1).bit_length()
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def scale(a,s):return (a[0]*s,a[1]*s) if s>=0 else (a[1]*s,a[0]*s)
def mul(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def point(x):return F(x),F(x)
def sfloor(v,H,g,delta):
    assert H>=2 and H&(H-1)==0
    theta=min(g,delta)/ (8*H)
    want=1+ceil_log2(1/theta)
    block=ceil(4*H/g)
    j=ceil_log2(block*want)
    assert (1<<j)//block>=want
    r=v;out=point(0)
    ideal=(v[0]+v[1])/2
    ideal_digit=ideal.numerator//ideal.denominator
    assert 0<=ideal_digit<H and ideal_digit+g<=v[0]<=v[1]<=ideal_digit+1-g
    for a in range(H.bit_length()-2,-1,-1):
        wt=1<<a
        t=scale(sub(r,point(wt)),F(1,4*H))
        assert -1<=t[0]<=t[1]<=1
        z=min(abs(t[0]),abs(t[1]))
        assert t[0]*t[1]>0 and z>=g/(8*H)
        s=ceil(1/(2*z));assert s<=block
        assert (1<<j)//s>=want
        if t[0]>0:bit=(1-theta,F(1));assert ideal_digit&wt
        else:bit=(F(0),theta);assert not ideal_digit&wt
        aiv=scale(bit,wt)
        out=add(out,aiv);r=sub(r,aiv);counts['soft_bit_intervals']+=1
    assert ideal_digit-delta<=out[0]<=out[1]<=ideal_digit+delta
    return out,ideal_digit
# Exact scalar identity, including negative sign and endpoints.
for d in range(2,17):
    for a in range(1,d+1):
        x=F(a,d);q=(1-x)/(1+x)
        for it in range(5):
            y=2*x/(1+x*x)
            assert (1-y)/(1+y)==q*q
            assert -2*x/(1+x*x)==2*(-x)/(1+(-x)**2)
            x=y;q=q*q;counts['soft_ratio_identities']+=1
for gran in (32,64,127,256):
    for _ in range(200):
        x=F(rng.randrange(-1000,1000),gran*7)
        g=F(1,257)
        bad=sum(1 for j in range(gran) if min((x+F(j,gran))%1,1-(x+F(j,gran))%1)<g)
        assert F(bad,gran)<=2*g+F(2,gran)
        counts['grid_margin_controls']+=1
for _ in range(35):
    m,k,l=[rng.randrange(1,5) for i in range(3)]
    N=max(2,m,k,l);D=m*l
    L=1<<rng.randrange(3,7)
    T=1<<ceil_log2(k*L*L);beta=8*T
    delta_out=F(1,beta**(D+6));delta_in=delta_out/(16*k*L)
    g=F(1,1024*N*N)
    # Choose floor arguments as exact real rational values on the good-margin set.
    A=[[rng.randrange(-L//2,L//2) for v in range(k)] for i in range(m)]
    B=[[rng.randrange(-L//2,L//2) for j in range(l)] for v in range(k)]
    IA=[];IB=[]
    for row in A:
        rr=[]
        for z in row:
            a,d=sfloor(point(F(z+L//2)+F(rng.randrange(1,16),16)),L,g,delta_in)
            assert d==z+L//2;rr.append(sub(a,point(L//2)))
        IA.append(rr)
    for row in B:
        rr=[]
        for z in row:
            a,d=sfloor(point(F(z+L//2)+F(rng.randrange(1,16),16)),L,g,delta_in)
            assert d==z+L//2;rr.append(sub(a,point(L//2)))
        IB.append(rr)
    c=[[sum(A[i][v]*B[v][j] for v in range(k)) for j in range(l)] for i in range(m)]
    shift=sum(F(T,beta**r) for r in range(1,D+1))+F(1,8*beta**D)
    ideal=shift;iv=point(shift)
    for v in range(k):
        p=q=point(0)
        pp=qq=F(0)
        for i in range(m):
            p=add(p,scale(IA[i][v],F(1,beta**(i+1))))
            pp+=F(A[i][v],beta**(i+1))
        for j in range(l):
            q=add(q,scale(IB[v][j],F(1,beta**(m*j))))
            qq+=F(B[v][j],beta**(m*j))
        iv=add(iv,mul(p,q));ideal+=pp*qq
    target=sum(F(c[i][j]+T,beta**(i+1+m*j)) for j in range(l) for i in range(m))+F(1,8*beta**D)
    assert ideal==target
    assert ideal-delta_out/4<=iv[0]<=iv[1]<=ideal+delta_out/4
    counts['packed_coefficients']+=D
    for j in range(l):
        for i in range(m):
            ideal*=beta;iv=scale(iv,beta)
            d=c[i][j]+T
            assert F(3,32)<=ideal-d<=F(1,4) and ideal.numerator//ideal.denominator==d
            out,dd=sfloor(iv,beta,F(1,16),delta_out)
            assert dd==d and d-delta_out<=out[0]<=out[1]<=d+delta_out
            iv=sub(iv,out);ideal-=d
            r=i+1+m*j
            assert ideal-F(1,beta**(D+6-r))<=iv[0]<=iv[1]<=ideal+F(1,beta**(D+6-r))
            counts['decoded_intervals']+=1
    assert ideal==F(1,8)
# Literal arbitrary rational input product comparison with known condition.
for _ in range(100):
    m,k,l=[rng.randrange(1,5) for i in range(3)];N=max(2,m,k,l)
    A=[[F(rng.randrange(-9,10),7) for v in range(k)] for i in range(m)]
    B=[[F(rng.randrange(-9,10),11) for j in range(l)] for v in range(k)]
    C=[[sum(A[i][v]*B[v][j] for v in range(k)) for j in range(l)] for i in range(m)]
    def norm2(t):return sum(x*x for row in t for x in row)
    an,bn,cn=map(norm2,(A,B,C))
    if not cn:continue
    K=1
    while K*K*cn<an*bn:K*=2
    eps=F(1,10);h=F(1,1<<ceil_log2(64*K*N*N/eps))
    assert eps/(128*K*N*N)<h<=eps/(64*K*N*N)
    s=max((abs(x) for row in A for x in row));t=max((abs(x) for row in B for x in row))
    assert an/(1024*N)**2<=s*s<=N*N*an and bn/(1024*N)**2<=t*t<=N*N*bn
    L=1<<ceil_log2(2*(1024*N/h+2))
    ua=F(rng.randrange(1,10),11);ub=F(rng.randrange(1,10),11)
    def quant(mat,s,u):
        out=[]
        for row in mat:
            rr=[]
            for x in row:
                y=x/(s*h)+L//2+u
                z=y.numerator//y.denominator-L//2
                assert -L//2<=z<L//2
                assert abs(x/(s*h)-z)<=1
                rr.append(z*s*h)
            out.append(rr)
        return out
    Aq=quant(A,s,ua);Bq=quant(B,t,ub)
    Cq=[[sum(Aq[i][v]*Bq[v][j] for v in range(k)) for j in range(l)] for i in range(m)]
    err=sum((C[i][j]-Cq[i][j])**2 for i in range(m) for j in range(l))
    assert err<=eps*eps*cn/64
    counts['relative_accuracy_cells']+=m*l
    counts['parameter_ledgers']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
