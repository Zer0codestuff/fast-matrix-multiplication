#!/usr/bin/env python3
"""Finite exact algebraic controls for compact scale windows and recovered polynomial eigentriplets."""
from fractions import Fraction as F
import random,json
from collections import Counter
C=Counter(); rng=random.Random(2612261005)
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
for case in range(400):
    d=rng.randint(1,15); big=(1<<rng.randint(80,400)) if case%3==0 else 0
    es={j:rng.randint(-400,400)+rng.randint(-3,3)*big for j in range(d+1) if j==0 or j==d or rng.randrange(3)}
    ts=hull(es);assert ts==brute(es)
    C["literal_tropical_breakpoints"]+=len(ts)
    L=rng.randint(3,14)
    # Points outside all windows must have unique dominant slope and gap >=L.
    candidates=[ts[0]-L-1,ts[-1]+L+1]+[t+F(k) for t in ts for k in (-L-2,L+2)]+[(x+y)/2 for x,y in zip(ts,ts[1:])]
    for x in candidates:
        if all(abs(x-t)>L for t in ts):
            vals=sorted((e+j*x,j) for j,e in es.items())
            assert vals[-1][0]-vals[-2][0]>=L
            C["literal_tropical_dominance_checks"]+=1
    # Merge outward integral log bins without iterating any absent gap.
    intervals=[]
    for t in ts:
        a,b=fl(t-L)-1,ce(t+L)+1
        if intervals and a<=intervals[-1][1]: intervals[-1]=(intervals[-1][0],max(intervals[-1][1],b))
        else: intervals.append((a,b))
    bins=sum(b-a for a,b in intervals)
    assert bins<=len(ts)*(2*L+4)
    if big:C["giant_binary_label_windows"]+=len(intervals)
    K=1<<(16*(d+1)-1).bit_length()
    for a,b in intervals:
        # Several actual subannuli at both ends, including huge labels.
        for e in set([a,b-1]):
            for j in set([0,K-1,rng.randrange(K)]):
                q=F(K+j,K);upper=F(K+j+1,K);u=upper/q
                assert 1<u<=1+F(1,16*(d+1))
                # w_l qphysical^l values as compact exact mantissa+exponent.
                weights={l:normalize_pair(q**l,es[l]+l*e) for l in es}
                mx=max(k for m,k in weights.values())
                normalized={l:(m,ex-mx) for l,(m,ex) in weights.items()}
                assert all(ex<=0 and 1<=m<2 for m,ex in normalized.values())
                assert max(ex for m,ex in normalized.values())==0
                # no exponent-span expansion; simulate drop of very tiny terms.
                for m,ex in normalized.values():
                    if ex<-96: assert m<2;C["compact_tiny_term_drops"]+=1
                    else: assert 0<m*F(1,1<<(-ex))<2
                C["actual_subannulus_compact_normalizations"]+=1
# Exact constructed matrix polynomials P=L diag(p_l) R with known
# dyadic/rational roots near a chart unit circle. Use fixed rational phases.
def polmul(a,b):
    c=[Z() for _ in range(len(a)+len(b)-1)]
    for j,x in enumerate(a):
        for k,y in enumerate(b):c[j+k]=c[j+k]+x*y
    return c
def peval(Cs,t):
    A=zero(len(Cs[0]),len(Cs[0][0]))
    for X in reversed(Cs):A=add(smul(A,t),X)
    return A
def companion(Cs,t):
    d=len(Cs)-1;n=len(Cs[0]);N=d*n;L=zero(N,N)
    top=cat([add(smul(Cs[d],t),Cs[d-1])]+[Cs[j] for j in range(d-2,-1,-1)])
    L[:n]=top
    for j in range(1,d):
        for k in range(n):
            L[j*n+k][(j-1)*n+k]=Z(-1);L[j*n+k][j*n+k]=t
    return L
def horner_column(Cs,t):
    d=len(Cs)-1;n=len(Cs[0]);return sum((smul(eye(n),t**j) for j in range(d-1,-1,-1)),[])
def matsum(Ms):
    z=zero(len(Ms[0]),len(Ms[0][0]))
    for a in Ms:z=add(z,a)
    return z
def row_blocks(w,n):
    return [[w[0][j:j+n]] for j in range(0,len(w[0]),n)]
phases=[Z(1),Z(-1),i,-i,Z(F(3,5),F(4,5)),Z(F(-3,5),F(4,5))]
eps=F(1,1<<12);tiny=F(1,1<<33)
for case in range(90):
    n=rng.randint(1,3);d=rng.randint(1,5)
    L,R=eye(n),eye(n)
    for j in range(n):
        for k in range(j+1,n):
            L[j][k]=Z(F(rng.randint(-3,3),16),F(rng.randint(-2,2),16))
            R[j][k]=Z(F(rng.randint(-3,3),16),F(rng.randint(-2,2),16))
    Li,Ri=inverse(L),inverse(R)
    K=1<<(16*(d+1)-1).bit_length()
    roots=[];Polys=[]
    for j in range(n):
        # finite true roots strictly inside the same normalized annulus;
        # repeated close labels are deliberate.
        rr=[]
        for k in range(d):
            r=1+F(rng.randint(20,60),64*K)
            rr.append((r,phases[(j+k+case)%len(phases)]))
        roots.append(rr);poly=[Z(1)]
        for r,ph in rr:poly=polmul(poly,[-r*ph,Z(1)])
        Polys.append(poly)
    Cs=[mm(mm(L,dia([p[j] for p in Polys])),R) for j in range(d+1)]
    while max(fro2(A) for A in Cs)>1:Cs=[smul(A,F(1,2)) for A in Cs]
    labels=[];rights=[];lefts=[]
    for j in range(n):
        for r,phase in roots[j]:
            t=r*phase;P=peval(Cs,t)
            x=col(Ri,[j]);y=[Li[j]]
            assert mm(P,x)==zero(n,1) and mm(y,P)==zero(1,n)
            L0=companion(Cs,t)
            z=sum((smul(x,t**k) for k in range(d-1,-1,-1)),[])
            if d==1:w=y
            else:
                blocks=[y,mm(y,add(smul(Cs[d],t),Cs[d-1]))]
                for k in range(2,d):
                    blocks.append(add(mm(y,Cs[d-k]),smul(blocks[-1],t)))
                w=cat(blocks)
            assert mm(L0,z)==zero(n*d,1) and mm(w,L0)==zero(1,n*d)
            # actual selected t and actual approximate vectors; label/radial
            # magnitude retained exactly rational. Independent dyadic rounding.
            rh=r+tiny*rng.choice([-1,1]);th=rh*phase
            assert 1<rh<1+F(1,K)
            zh=rndmat(z,36);wh=rndmat(w,36)
            zh=[[a[0]+Z(tiny*rng.randint(-2,2), tiny*rng.randint(-2,2))] for a in zh]
            wh=[[a+Z(tiny*rng.randint(-2,2),tiny*rng.randint(-2,2)) for a in wh[0]]]
            P1=peval(Cs,th);L1=companion(Cs,th)
            rr=mm(L1,zh);ll=mm(wh,L1)
            xr=zh[-n:];yr=[wh[0][:n]]
            assert fro2(xr)>=fro2(zh)/F(16*d)
            assert fro2(yr)>=fro2(wh)/F(100*(d+1)**3*n*n)
            # Exact right recurrence and direct top residual identity.
            blocks=[zh[k*n:(k+1)*n] for k in range(d)]
            e=[sub(blocks[k],smul(xr,th**(d-1-k))) for k in range(d)]
            assert e[-1]==zero(n,1)
            for k in range(1,d):
                assert sub(smul(e[k],th),e[k-1])==rr[k*n:(k+1)*n]
                C["exact_lower_recovery_cells"]+=n
            topcoeff=[add(smul(Cs[d],th),Cs[d-1])]+[Cs[k] for k in range(d-2,-1,-1)]
            err=matsum([mm(A,B) for A,B in zip(topcoeff,e)])
            assert sub(rr[:n],err)==mm(P1,xr)
            # Left one-sided identity, direct companion-times-monomial bank.
            mon=horner_column(Cs,th)
            assert mm(L1,mon)==P1+zero((d-1)*n,n)
            assert mm(ll,mon)==mm(yr,P1)
            C["exact_left_recovery_cells"]+=n*n
            # Both residuals genuinely tiny relative to block norms.
            assert fro2(mm(P1,xr))<eps**2 * fro2(xr)/64
            assert fro2(mm(yr,P1))<eps**2 * fro2(yr)/64
            # Exact compatible two-sided correction with unnormalized x,y row.
            rvec=mm(P1,xr); ell=mm(yr,P1);xx=fro2(xr);yy=fro2(yr)
            yr_col=adj(yr);con=mm(yr,rvec)[0][0]
            A=smul(mm(rvec,adj(xr)), -F(1)/xx)
            B=smul(mm(yr_col,ell),-F(1)/yy)
            M=add(add(A,B),smul(mm(yr_col,adj(xr)),con/(xx*yy)))
            assert mm(M,xr)==smul(rvec,-1) and mm(yr,M)==smul(ell,-1)
            # choose rational weights (positive for nonzero coefficient only)
            ws=[F(1) if fro2(A)>0 else F(0) for A in Cs]
            den=sum(ws[k]*rh**k for k in range(d+1))
            ds=[smul(M,ws[k]*(phase.conj()**k)/den) for k in range(d+1)]
            assert peval(ds,th)==M
            assert mm(peval([add(A,B) for A,B in zip(Cs,ds)],th),xr)==zero(n,1)
            assert mm(yr,peval([add(A,B) for A,B in zip(Cs,ds)],th))==zero(1,n)
            C["exact_compatible_eigentriplet_cells"]+=n*n*(d+1)
            labels.append(th);rights.append(xr);lefts.append(yr)
            C["actual_nearby_root_pairs"]+=1
    # Literal single padded batched polynomial residual product in both directions.
    X=cat(rights); Y=sum(lefts,[])
    powers=[dia([t**k for t in labels]) for k in range(d+1)]
    Bstack=sum((mm(X,W) for W in powers),[])
    Rbatch=mm(cat(Cs),Bstack)
    Lbatch=mm(cat([mm(W,Y) for W in powers]),sum(Cs,[]))
    for k,t in enumerate(labels):
        P1=peval(Cs,t)
        assert col(Rbatch,[k])==mm(P1,rights[k])
        assert [Lbatch[k]]==mm(lefts[k],P1)
        C["literal_batched_residual_cells"]+=2*n
    # All constructed true and approximate labels partition into fixed cells
    # consistently by small radial shifts and exact rational squared moduli.
    true=[r*phase for rr in roots for r,phase in rr]
    assert len(labels)==len(true)==n*d
    for t,u in zip(true,labels):assert (t-u).a2()<eps**2*t.a2()
    C["complete_constructed_multiplicity_labels"]+=n*d
# Literal independent chart outputs, with repeated labels and enormous
# exponent separation. Only the exact local radius filter selects entries;
# each selected value matched to its common compact reference label.
for case in range(120):
    K=64
    e0=(1<<rng.randint(100,300)) if case%2==0 else rng.randint(-200,200)
    bins=[-e0,0,e0] if e0 else [-10,0,10]
    # arbitrary scales not contiguous, exact boundaries retained as mantissas
    expected=[];selected=[]
    for e in sorted(set(bins)):
        for j in range(0,K,8):
            low=F(K+j,K);hi=F(K+j+1,K);u=hi/low
            vals=[Z(0),Z(2),Z(F(1,2))]  # possible foreign-root labels safely outside
            local=[]
            for _ in range(rng.randint(1,4)):
                rr=low+(hi-low)*F(rng.randint(2,6),8)
                phase=rng.choice(phases)
                true_t=rr/low*phase
                approx_t=(rr/low+F(rng.choice([-1,1]),1<<32))*phase
                expected.append((e,j,true_t))
                vals.append(approx_t);local.append((e,j,approx_t))
                assert (true_t-approx_t).a2()<F(1,1<<48)*true_t.a2()
            rng.shuffle(vals)
            got=[(e,j,t) for t in vals if F(1)<t.a2()<u*u]
            assert sorted((e,j,t.r,t.i) for e,j,t in got)==sorted((e,j,t.r,t.i) for e,j,t in local)
            selected.extend(got)
            C["literal_independent_chart_radius_filters"]+=len(vals)
    assert len(selected)==len(expected)
    C["literal_cross_chart_complete_labels"]+=len(selected)
print(json.dumps(dict(sorted(C.items())),indent=2))
