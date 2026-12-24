from fractions import Fraction as F
import random,json
rng=random.Random(921432)
def qpow(n):
    q=1
    while q*4<=n:q*=4
    return q
def prefix(r):
    out=[];pos=0
    while pos<r:
        d=qpow(r-pos)
        if pos%d: raise AssertionError((pos,d))
        out.append((pos,d));pos+=d
    return out
def suffix(r,q):
    out=[];pos=r
    while pos<q:
        d=qpow(q-pos)
        while pos%d:d//=4
        out.append((pos,d));pos+=d
    return out
def sign(x):
    p=0
    while x:
        p^=(x&3)==3;x>>=2
    return -1 if p else 1
def fw(v):
    v=list(v);k=1
    while k<len(v):
        for j in range(0,len(v),2*k):
            for i in range(j,j+k):
                a,b=v[i],v[i+k];v[i],v[i+k]=a+b,a-b
        k*=2
    return v
def layout(n):
    q=qpow(n);t,r=divmod(n,q)
    base=[list(range(i*q,(i+1)*q)) for i in range(t)]
    small=[list(range(t*q+j,t*q+j+d)) for j,d in prefix(r)]
    A=base+small
    B=[list(range(t*q,n))+list(range(r,q))]+base[1:]+[list(range(j,j+d)) for j,d in prefix(r)]
    D=[0]*n
    for j,d in prefix(r):
        for x in range(d):D[j+x]=D[t*q+j+x]=sign(x)
    for j,d in suffix(r,q):
        for x in range(d):D[j+x]=sign(x)
    for b in base[1:]:
        for x,i in enumerate(b):D[i]=sign(x)
    assert all(D)
    return q,A,B,D
def stage(v,blocks,q):
    out=[0]*len(v)
    for B in blocks:
        m=len(B);k=1
        while k*k<m:k*=2
        qk=1
        while qk*qk<q:qk*=2
        outvals=fw(v[i] for i in B)
        for i,s in zip(B,outvals):out[i]=s*(qk//k)
    return out
def app(v,L,rev=False):
    q,A,B,D=L
    if rev:A,B=B,A
    return stage([d*x for d,x in zip(D,stage(v,A,q))],B,q)
nc=0;ni=0;nv=0;ns=0
for k in range(7):
    n=4**k;v=fw(sign(x) for x in range(n));assert all(abs(z)==2**k for z in v);ns+=n
for n in range(1,129):
    L=layout(n);q=L[0]
    for j in range(n):
        v=[int(i==j) for i in range(n)];c=app(v,L)
        assert all(n*z*z<=36*q*q for z in c)
        assert app(c,L,True)==[q*q*x for x in v];ni+=1;nc+=n
for n in [129,255,257,511,513,769,1023,1025,2049,4095,4097]:
    L=layout(n);q=L[0]
    for _ in range(5):
        v=[rng.randrange(-5,6) for i in range(n)]
        assert app(app(v,L),L,True)==[q*q*x for x in v];nv+=1
# Exact power-of-two step selection relative to common scalar and SR moments.
ng=0
for b in range(3,14):
    K=2**(b-1)-1
    for _ in range(80):
        m=rng.randrange(-100000,100001)
        if m==0:continue
        d=F(1)
        while abs(m)>d*(K-1):d*=2
        while abs(m)<=d*(K-1)/2:d/=2
        assert abs(m)<=d*(K-1) and abs(m)>d*(K-1)/2
        l=m//d;p=F(m)/d-l
        assert l>=-K and l+1<=K
        vals=[(l*d,1-p),((l+1)*d,p)]
        assert sum(x*w for x,w in vals)==m
        assert sum((x-m)**2*w for x,w in vals)<=d*d/4;ng+=1
# Relative all-order noise perturbation of rational gauges by near-identity factors.
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def trn(A):return [list(x) for x in zip(*A)]
def add(A,B):return [[x+y for x,y in zip(u,v)] for u,v in zip(A,B)]
def sc(c,A):return [[c*x for x in u] for u in A]
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def inv(A):
    n=len(A); aug=[list(r)+I(n)[i] for i,r in enumerate(A)]
    for i in range(n):
        k=next(j for j in range(i,n) if aug[j][i])
        aug[i],aug[k]=aug[k],aug[i];v=aug[i][i];aug[i]=[x/v for x in aug[i]]
        for j in range(n):
            if j!=i:
                v=aug[j][i];aug[j]=[x-v*y for x,y in zip(aug[j],aug[i])]
    return [r[n:] for r in aug]
def nf(A):return sum(x*x for row in A for x in row)
def tr(A):return sum(A[i][i] for i in range(len(A)))
def loss(A,a,b):
    M=P=I(len(A[0]));n=len(A[0])
    for B,c,d in zip(A,a,b):
        M=add(mm(mm(trn(B),M),B),sc(c*nf(B)*tr(M),I(len(B[0]))))
        M=add(M,sc(n*d*tr(M),I(len(M))))
        P=mm(P,B)
    return tr(M)-nf(P),P
np=0
for L in range(1,6):
 for _ in range(10):
    n=[rng.randrange(1,5) for i in range(L+1)]
    A=[[[F(rng.randrange(-4,5)) for j in range(n[i+1])] for k in range(n[i])] for i in range(L)]
    a=[F(rng.randrange(1,4),50) for i in range(L)];b=[F(rng.randrange(0,4),50) for i in range(L)]
    theta=F(1,12)
    G=[I(n[0])]+[add(I(n[i]),[[theta*F(rng.randrange(-1,2),n[i]) for j in range(n[i])] for k in range(n[i])]) for i in range(1,L)]+[I(n[-1])]
    B=[mm(mm(inv(G[i]),A[i]),G[i+1]) for i in range(L)]
    f,P=loss(A,a,b);g,Q=loss(B,a,b)
    bound=((1+theta)/(1-theta))**(2*L)
    assert P==Q and f/bound<=g<=f*bound;np+=1
print(json.dumps(dict(chunk_walsh_positions=ns,exact_transform_columns=ni,flat_entry_positions=nc,large_exact_vector_replays=nv,stochastic_integer_grid_checks=ng,gauge_objective_checks=np),sort_keys=True,indent=2))
