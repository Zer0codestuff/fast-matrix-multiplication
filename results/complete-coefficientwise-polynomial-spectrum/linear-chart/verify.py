#!/usr/bin/env python3
"""Exact compact centered chart and contracting companion algebra."""
from fractions import Fraction as F
import random,json
from collections import Counter
C=Counter(); rng=random.Random(2612261020)
class Z:
    __slots__=("r","i")
    def __init__(self,r=0,i=0): self.r,self.i=F(r),F(i)
    @staticmethod
    def co(x):return x if isinstance(x,Z) else Z(x)
    def __add__(s,x):
        x=Z.co(x);return Z(s.r+x.r,s.i+x.i)
    __radd__=__add__
    def __neg__(s):return Z(-s.r,-s.i)
    def __sub__(s,x):return s+-Z.co(x)
    def __rsub__(s,x):return Z.co(x)+-s
    def __mul__(s,x):
        x=Z.co(x);C["exact_complex_scalar_products"]+=1
        return Z(s.r*x.r-s.i*x.i,s.r*x.i+s.i*x.r)
    __rmul__=__mul__
    def __truediv__(s,x):
        x=Z.co(x);d=x.a2();assert d;z=s*x.conj();return Z(z.r/d,z.i/d)
    def __pow__(s,k):
        assert k>=0
        z=Z(1);b=s
        while k:
            if k&1:z=z*b
            k//=2
            if k:b=b*b
        return z
    def conj(s):return Z(s.r,-s.i)
    def a2(s):return s.r*s.r+s.i*s.i
    def __eq__(s,x):
        x=Z.co(x);return s.r==x.r and s.i==x.i
    def __bool__(s):return bool(s.r or s.i)
i=Z(0,1)
def eye(n):return [[Z(int(j==k)) for j in range(n)] for k in range(n)]
def zero(n,m):return [[Z() for j in range(m)] for k in range(n)]
def dia(ds):
    d=zero(len(ds),len(ds))
    for j,x in enumerate(ds):d[j][j]=Z.co(x)
    return d
def tr(A):return [list(c) for c in zip(*A)]
def adj(A):return [[x.conj() for x in c] for c in zip(*A)]
def mm(A,B):
    BB=tr(B);return [[sum((x*y for x,y in zip(row,c)),Z()) for c in BB] for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def smul(A,k):return [[x*k for x in a] for a in A]
def fro2(A):return sum(x.a2() for a in A for x in a)
def col(A,js):return [[a[j] for j in js] for a in A]
def cat(Bs):return [sum((list(x) for x in rows),[]) for rows in zip(*Bs)]
def inverse(A):
    n=len(A);T=cat([A,eye(n)])
    for k in range(n):
        p=next(j for j in range(k,n) if T[j][k])
        T[k],T[p]=T[p],T[k];d=T[k][k];T[k]=[x/d for x in T[k]]
        for j in range(n):
            if j!=k:
                x=T[j][k]; T[j]=[z-x*w for z,w in zip(T[j],T[k])]
    assert [a[:n] for a in T]==eye(n)
    return [a[n:] for a in T]
def rnd(x,b):
    q=1<<b;return Z(F(round(x.r*q),q),F(round(x.i*q),q))
def rndmat(A,b): return [[rnd(x,b) for x in a] for a in A]
def fl(x):return x.numerator//x.denominator
def ce(x):return -fl(-x)
def fl_log2(x):
    assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if e>=0:
        if x<F(1<<e):e-=1
    elif x<F(1,1<<(-e)):e-=1
    return e
def normalize_pair(m,e):
    if not m:return F(0),0
    k=fl_log2(m)
    return (m/F(1<<k) if k>=0 else m*(1<<(-k))),e+k
# Exact tropical breakpoints: independent brute upper-envelope intersection
# cross-check against slope hull with exact rational exponents.
def hull(es):
    V=[]
    for j,e in sorted(es.items()):
        while V:
            k,f,x=V[-1];t=F(f-e,j-k)
            if x is None or t>x:break
            V.pop()
        if not V:V.append((j,e,None))
        else:
            k,f,x=V[-1];V.append((j,e,F(f-e,j-k)))
    return [x for j,e,x in V if x is not None]
def brute(es):
    out=set()
    for j,e in es.items():
        for k,f in es.items():
            if k>j:
                t=F(e-f,k-j);v=e+j*t
                if all(g+l*t<=v for l,g in es.items()):out.add(t)
    return sorted(out)

# Exact rational log-coordinate cut controls; model rounded compact cut logs
# by rational deviations smaller than e0 (actual dyadic mantissa accuracy
# established in proof). Do not enumerate absent bins.
for case in range(600):
    d=rng.randint(1,20);huge=(1<<rng.randint(80,400)) if case%2==0 else 0
    es={j:rng.randint(-250,250)+rng.randint(-3,3)*huge for j in range(d+1) if j==0 or j==d or rng.randrange(3)}
    ts=hull(es);assert ts==brute(es)
    L=rng.randint(4,20);e0=F(1,1000*(d+1))
    groups=[]
    for t in ts:
        a,b=t-L,t+L
        if groups and a<=groups[-1][1]:groups[-1]=(groups[-1][0],max(groups[-1][1],b))
        else:groups.append((a,b))
    # outward merged intervals and rounded internal breakpoints.
    gs=[(a-e0,b+e0) for a,b in groups]
    rounded={t:t+e0*F(rng.randint(-5,5),6) for t in ts}
    points=sorted(set([v for a,b in gs for v in (a,b)]+list(rounded.values())))
    count=0
    for a,b in zip(points,points[1:]):
        mid=(a+b)/2
        if not any(x<=mid<=y for x,y in gs):continue
        count+=1
        assert b-a<=2*L+4*e0
        xm=mid+e0*F(rng.randint(-1,1),20)
        j=max(es,key=lambda k:es[k]+k*xm)
        for t in (a,b):
            top=max(e+k*t for k,e in es.items())
            assert top-(es[j]+j*t)<=5*d*e0
            C["literal_rounded_cut_dominance_bounds"]+=1
        C["actual_centered_log_intervals"]+=1
    assert count<=3*len(ts)+2
    if huge:C["giant_binary_log_windows"]+=len(gs)
def invpow(t,k):return t**k if k>=0 else Z(1)/(t**(-k))
def cen_aux(n,d,h,t,U):
    rows=[]
    for k in range(d):
        if k==h:continue
        R=zero(n,d*n)
        for j in range(n):
            if k<h:
                R[j][k*n+j]=t;R[j][(k+1)*n+j]=Z(-1)
            else:
                R[j][k*n+j]=Z(1);R[j][(k-1)*n+j]=-t/U
        rows+=R
    return rows
def Cblocks(Cs,U,h):
    return [smul(A,U**max(k-h,0)) for k,A in enumerate(Cs)]
def center(Cs,t,U,h):
    n=len(Cs[0]);d=len(Cs)-1
    Bs=Cblocks(Cs,U,h)
    Top=cat(Bs[:d-1]+[add(Bs[d-1],smul(Bs[d],t/U))])
    return Top+cen_aux(n,d,h,t,U)
def mon(d,n,h,t,U):
    return sum((smul(eye(n),invpow(t,k-h) if k<=h else (t/U)**(k-h)) for k in range(d)),[])
def val(Cs,t):
    A=zero(len(Cs[0]),len(Cs[0]))
    for X in reversed(Cs):A=add(smul(A,t),X)
    return A
phases=[Z(1),Z(-1),i,-i,Z(F(3,5),F(4,5))]
tiny=F(1,1<<35)
for case in range(240):
    n=rng.randint(1,3);d=rng.randint(1,7)
    j=rng.choice([0,d,rng.randrange(d+1)])
    h=min(j,d-1);U=F(1<<rng.randint(0,12))
    r=rng.choice([F(1),U,(1+U)/2]);t=r*rng.choice(phases)
    Cs=[]
    for k in range(d+1):
        Cs.append([[Z(F(rng.randint(-5,5),32),F(rng.randint(-5,5),32))/U**max(k-j,0) for l in range(n)] for q in range(n)])
    # Force exact root with nonzero pivot body coefficient from the others
    # (all n eigendirections here are valid; no generic gap assumption).
    Cs[j]=smul(val([A if k!=j else zero(n,n) for k,A in enumerate(Cs)],t),-invpow(t,-j))
    assert val(Cs,t)==zero(n,n)
    S=center(Cs,t,U,h);Fh=mon(d,n,h,t,U)
    assert mm(S,Fh)==smul(val(Cs,t),invpow(t,-h))+zero((d-1)*n,n)
    assert fro2(Fh)<=d*n
    other=[k*n+l for k in range(d) if k!=h for l in range(n)]
    if d>1:
        Baux=col(S[n:],other);Bi=inverse(Baux)
        assert fro2(Bi)<=F((d-1)**2*n,1)
    # exact right and left eigenvectors then independent tiny perturbations
    x=col(eye(n),[rng.randrange(n)]);z=mm(Fh,x)
    y=[tr(eye(n))[rng.randrange(n)]]
    if d>1:
        Cbody=col(S[:n],other)
        w=cat([y,smul(mm(mm(y,Cbody),Bi),-1)])
    else:w=y
    assert mm(S,z)==zero(n*d,1) and mm(w,S)==zero(1,n*d)
    # t may be large; scale draw so residual tiny in the actual chart
    eps0=tiny/(1+U)**2
    zh=[[a[0]+Z(eps0*rng.randint(-2,2),eps0*rng.randint(-2,2))] for a in z]
    wh=[[a+Z(eps0*rng.randint(-2,2),eps0*rng.randint(-2,2)) for a in w[0]]]
    rr=mm(S,zh);ll=mm(wh,S);xr=zh[h*n:(h+1)*n];yr=[wh[0][:n]]
    # exact body and lower correction norms from contracting directions
    E=sub(zh,mm(Fh,xr))
    assert fro2(E)<=d*d*fro2(rr[n:])
    assert fro2(xr)>=fro2(zh)/F(4*d)
    assert mm(ll,Fh)==smul(mm(yr,val(Cs,t)),invpow(t,-h))
    for k in range(h):
        a,b=zh[k*n:(k+1)*n],zh[(k+1)*n:(k+2)*n]
        assert sub(smul(a,t),b)==rr[(k+1)*n:(k+2)*n]
        C["exact_centered_low_recurrence_cells"]+=n
    for k in range(h+1,d):
        a,b=zh[k*n:(k+1)*n],zh[(k-1)*n:k*n]
        assert sub(a,smul(b,t/U))==rr[k*n:(k+1)*n]
        C["exact_centered_high_recurrence_cells"]+=n
    B=Cblocks(Cs,U,h)
    # Literal weighted batched body evaluation of Laurent polynomial with
    # bounded scalar monomial factors in both directions. Use three labels
    # sharing this chart, possibly at both endpoints.
    X=cat([xr,x,xr]); ts=[t,F(1)*i,U*Z(1)]
    blocks=[]
    for k in range(d+1):
        ds=dia([invpow(v,k-h) if k<=h else (v/U)**(k-h) for v in ts])
        assert all(ds[l][l].a2()<=1 for l in range(3))
        blocks+=mm(X,ds)
    out=mm(cat(B),blocks)
    for k,v in enumerate(ts):
        assert col(out,[k])==smul(mm(val(Cs,v),col(X,[k])),invpow(v,-h))
        C["literal_centered_batched_laurent_cells"]+=n
    C["literal_centered_body_identity_cells"]+=n*n*d
    C["actual_centered_perturbed_recovery_pairs"]+=1
    C["center_at_endpoint_cases"]+=int(j==0 or j==d)
print(json.dumps(dict(sorted(C.items())),indent=2))
