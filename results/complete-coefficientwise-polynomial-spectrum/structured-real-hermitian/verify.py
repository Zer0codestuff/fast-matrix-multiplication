#!/usr/bin/env python3
"""Finite exact controls for phase-safe real/Hermitian polynomial spectrum companion."""
from fractions import Fraction as F
import random,json
from collections import Counter
C=Counter(); rng=random.Random(2612261010)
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

def det2(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def trace2(A):return A[0][0]+A[1][1]
# Exact covariance from two independent real variables and rotation-weight
# projection. The determinant density factor uses signed phase area, not
# assumption that all evaluation points have full complex variance.
for _ in range(1600):
    a=Z(F(rng.randint(-8,8),8),F(rng.randint(-8,8),8))
    b=Z(F(rng.randint(-8,8),8),F(rng.randint(-8,8),8))
    if not(a or b):continue
    Q=[[Z(a.r*a.r+b.r*b.r),Z(a.r*a.i+b.r*b.i)],
       [Z(a.r*a.i+b.r*b.i),Z(a.i*a.i+b.i*b.i)]]
    trq=a.a2()+b.a2();detq=(a.r*b.i-a.i*b.r)**2
    assert trace2(Q)==Z(trq) and det2(Q)==Z(detq)
    c=F(3,5);s=F(rng.choice([-4,4]),5)
    R=[[Z(c),Z(-s)],[Z(s),Z(c)]]
    W=mm(mm(R,Q),tr(R));assert trace2(W)==Z(trq) and det2(W)==Z(detq)
    f=F(rng.randint(0,20),20); M=add(smul(Q,f),smul(W,1-f))
    assert trace2(M)==Z(trq)
    assert det2(M).r>=detq/2
    assert max(Q[0][0].r,Q[1][1].r)>=trq/2
    C["literal_two_coefficient_covariances"]+=1
    C["literal_rotated_projection_covariances"]+=1
    C["degenerate_phase_covariance_cases"]+=int(not detq)
# Sparse powers phase degeneracy: exact rational unit phases and weighted
# determinant of coefficient covariance. Degenerate far-from-real points
# such as i with even exponent differences must use the linear bound.
phases=[Z(1),Z(-1),i,-i,Z(F(3,5),F(4,5)),Z(F(-3,5),F(4,5))]
for _ in range(700):
    j,k=sorted(rng.sample(range(21),2))
    t=rng.choice(phases); a=t**j*F(rng.randint(1,7),8);b=t**k*F(rng.randint(1,7),8)
    d=(a.r*b.i-a.i*b.r)**2
    assert d==((t**(k-j)).i)**2*a.a2()*b.a2()
    C["exact_sparse_phase_determinants"]+=1
    C["far_nonreal_phase_degeneracies"]+=int(not d and bool(t.i))
# Exact rational surrogate for summed angular small balls. In turns,
# |sin(2pi*m theta)| >= 4m distance(theta, nearest ell/(2m))
# for distances <= 1/(4m). This makes a computable upper bound for
# the circular sample sum, with the linear term near rays.
def raydist(x,m):
    r=x*(2*m);a=F(fl(r),2*m);b=a+F(1,2*m)
    return min(x-a,b-x)
for _ in range(400):
    m=rng.randint(1,25);N=rng.randint(10*m+1,60*m+100)
    s=F(1,N);shift=F(rng.randint(0,21),23)
    mass=F()
    for k in range(N):
        x=(k+shift)/N;d=raydist(x,m)
        mass+=s if not d else min(s,s*s/(4*m*d))
        C["exact_circle_sample_majorants"]+=1
    # crude harmonic ceiling log_2 N+1, enough for proof sum rate
    assert mass<=16*m*s+16*s*(N.bit_length()+1)
    C["literal_circle_degeneracy_sum_guards"]+=1
# Construct safe angular offsets by checking rational points in small mesh
# intervals. This is purely an exact finite illustration of the proof's
# deterministic forbidden-length argument, not used by the eigensolver.
for D in range(1,18):
    h=F(1,32);delta= h/F(256*(D+1)**2)
    rays=sorted({F(ell,2*m) for m in range(1,D+1) for ell in range(2*m)})
    assert 2*delta*len(rays)<h/16
    chosen=[]
    for j in range(32):
        lo=F(j,32)+h/32
        hi=lo+h/8
        cand=None
        for t in range(257):
            x=lo+(hi-lo)*F(t,256)
            if all(raydist(x,m)>=delta for m in range(1,D+1)):
                cand=x;break
        assert cand is not None
        chosen.append(cand)
        assert all(raydist(cand,m)>=delta for m in range(1,D+1))
        C["exact_safe_angular_ray_guards"]+=D
    assert all(0<chosen[k+1]-chosen[k] <2*h for k in range(31))
# Literal real block eigensystem labels/vectors inherited by normalized
# polynomial companion pairs. For real S,T, both matched columns/rows
# are exactly conjugate; normalization does not change eigenvalues.
for _ in range(140):
    n=rng.randint(2,7);S,T=eye(n),eye(n)
    for j in range(n):
        for k in range(j+1,n):
            S[j][k]=Z(F(rng.randint(-3,3),16));T[j][k]=Z(F(rng.randint(-3,3),16))
    D=eye(n);c=F(rng.randint(-6,6),8);s=F(rng.randint(1,8),16)
    D[0][0]=D[1][1]=Z(c);D[0][1]=Z(s);D[1][0]=Z(-s)
    Si,Ti=inverse(S),inverse(T);A=mm(mm(S,D),Ti);B=mm(S,Ti)
    vp=zero(n,1);vp[0][0]=Z(1);vp[1][0]=i
    wp=adj(vp); x=mm(T,vp);y=mm(wp,Si);lam=Z(c,s)
    assert mm(A,x)==smul(mm(B,x),lam)
    assert mm(y,A)==smul(mm(y,B),lam)
    xb=[[a.conj() for a in row] for row in x];yb=[[a.conj() for a in row] for row in y]
    assert mm(A,xb)==smul(mm(B,xb),lam.conj()) and mm(yb,A)==smul(mm(yb,B),lam.conj())
    C["literal_real_block_eigentriplet_cells"]+=4*n
# Hermitian real-label correction, exact non-unit vector formulas.
for n in range(2,8):
    for _ in range(15):
        R=[[Z(F(rng.randint(-8,8),16),F(rng.randint(-8,8),16)) for j in range(n)] for k in range(n)]
        P=add(R,adj(R));x=[[Z(F(rng.randint(-5,5),8),F(rng.randint(-5,5),8))] for j in range(n)]
        if not fro2(x):x[0][0]=Z(1)
        r=mm(P,x);q=fro2(x);a=mm(adj(x),r)[0][0]
        assert not a.i
        D=add(smul(add(mm(r,adj(x)),mm(x,adj(r))),-F(1)/q),smul(mm(x,adj(x)),a/(q*q)))
        assert D==adj(D) and mm(add(P,D),x)==zero(n,1)
        C["exact_hermitian_compatible_correction_cells"]+=n*n
# Common-spectrum forward matching + augmented conjugation-safe coarsening
# inside one near-unit chart. Actual approximate roots deliberately lose
# exact conjugation prior to coarsening. Near-real pairs and separate
# complex pairs both exercised, with literal multiplicities.
for _ in range(240):
    h=F(1,1<<12);tiny=F(1,1<<30)
    truth=[]
    truth += [Z(F(1,1)+F(1,1<<10),tiny), Z(F(1,1)+F(1,1<<10),-tiny)]
    for j in range(rng.randint(1,5)):
        c=Z(F(3,5)+j*tiny,F(4,5)-j*tiny)
        truth += [c,c.conj()]
    truth += [Z(-1)]
    n=len(truth)
    hats=[z+Z(tiny*rng.randint(-2,2),tiny*rng.randint(-2,2)) for z in truth]
    pts=hats+[z.conj() for z in hats];P=list(range(2*n))
    def root(j):
        while P[j]!=j:P[j]=P[P[j]];j=P[j]
        return j
    for j in range(2*n):
        for k in range(j):
            if (pts[j]-pts[k]).a2()<=h*h:P[root(j)]=root(k)
    groups={}
    for j in range(2*n):groups.setdefault(root(j),[]).append(j)
    out={}
    for a,items in groups.items():
        js=[j for j in items if j<n]
        a2=root((items[0]+n)%(2*n))
        assert all(root((j+ n)%(2*n))==a2 for j in items)
        js2=[j for j in groups[a2] if j<n]
        assert len(js)==len(js2)
        if a==a2:
            cent=Z(pts[items[0]].r)
            assert not cent.i
            for j in js:out[j]=cent
        else:
            # choose one from the two paired components; overwrite by same
            # conjugate choice only if already assigned, otherwise initialize.
            if not any(j in out for j in js):
                cent=pts[items[0]]
                for j in js:out[j]=cent
                for j in js2:out[j]=cent.conj()
    assert len(out)==n
    vals=[out[j] for j in range(n)]
    for j,z in enumerate(vals):
        assert (z-truth[j]).a2()<F(1,1<<16)*truth[j].a2()
        assert sum(w==z for w in vals)==sum(w==z.conj() for w in vals)
        C["literal_common_conjugate_coarsened_labels"]+=1
print(json.dumps(dict(sorted(C.items())),indent=2))
