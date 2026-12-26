"""Finite exact rational certificates for the harmonic/low-rank-window compiler.
Decimal Jacobi only proposes short ordinary local factors and a fine independent
reference. All asserted residuals, counts, Schur/low-rank/implicit-action identities
and spectral enclosures are checked with Fraction. No timing/continuum claim."""
from fractions import Fraction as F
from decimal import Decimal as DD, localcontext
from collections import Counter
import json, random
R=random.Random(968520); C=Counter()
def p2(e): return F(2**e) if e>=0 else F(1,2**(-e))
def lg(x):
    x=abs(F(x)); assert x
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<p2(e): e-=1
    return e
def rnd(x,b): return F(round(F(x)*p2(b)),p2(b))
def rel(x,b):
    if not x:return F(0)
    s=p2(lg(x)-b);return round(F(x)/s)*s
def Z(m,n):return [[F(0) for _ in range(n)] for _ in range(m)]
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def diag(ds):return [[d if j==i else F(0) for j in range(len(ds))] for i,d in enumerate(ds)]
def tr(A):return [list(x)for x in zip(*A)]
def add(A,B,s=1):return [[x+s*y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(A,s):return [[x*s for x in a]for a in A]
def mm(A,B):
    if not A:return []
    if not B:return Z(len(A),0)
    return [[sum((x*y for x,y in zip(a,b)),F(0)) for b in zip(*B)]for a in A]
def mv(A,y):return [sum((a*b for a,b in zip(r,y)),F(0))for r in A]
def sub(A,I,J):return [[A[i][j]for j in J]for i in I]
def norm2(A):return sum((x*x for r in A for x in r),F(0))
def absm(A):return max([abs(x)for r in A for x in r]+[F(0)])
def catdiag(*As):
    T=Z(sum(map(len,As)),sum(map(len,As)));o=0
    for A in As:
        for i,r in enumerate(A):
            T[o+i][o:o+len(A)]=r
        o+=len(A)
    return T
def inv(A):
    n=len(A)
    if not n:return []
    T=[r[:]+e for r,e in zip(A,eye(n))]
    for j in range(n):
        i=next(i for i in range(j,n)if T[i][j]); T[j],T[i]=T[i],T[j]
        d=T[j][j];T[j]=[x/d for x in T[j]]
        for i in range(n):
            if i==j:continue
            u=T[i][j]
            if u:T[i]=[x-u*y for x,y in zip(T[i],T[j])]
    return [r[n:]for r in T]
def inertia(A):
    """Exact symmetric pivot/congruence; a nonzero offdiag with all diag zero
       uses its 2x2 nonsingular indefinite block."""
    A=[r[:]for r in A];p=q=z=0
    while A:
        n=len(A); ii=next((i for i in range(n)if A[i][i]),None)
        if ii is not None:
            v=A[ii][ii];p+=v>0;q+=v<0;J=[j for j in range(n)if j!=ii]
            A=[[A[i][j]-A[i][ii]*A[ii][j]/v for j in J]for i in J]
        else:
            ij=next(((i,j)for i in range(n)for j in range(i+1,n)if A[i][j]),None)
            if ij is None:z+=n;break
            i,j=ij;v=A[i][j];p+=1;q+=1;J=[t for t in range(n)if t not in(i,j)]
            A=[[A[u][w]-(A[u][i]*A[j][w]+A[u][j]*A[i][w])/v for w in J]for u in J]
    return (p,q,z)
def psd(A):return inertia(A)[1]==0
def dc(x):return DD(x.numerator)/DD(x.denominator)
def eig(A,bits=170):
    """Bounded or high-precision reference via a Decimal proposal, checked exactly."""
    n=len(A)
    if not n:return [],[]
    s=p2(lg(absm(A))) if absm(A) else F(1)
    with localcontext() as ctx:
        ctx.prec=int((bits+70)*.302)+20
        H=[[dc(x/s)for x in a]for a in A]
        U=[[DD(i==j)for j in range(n)]for i in range(n)]
        tol=DD(2)**(-(bits+15))
        for _ in range(1000*n*n):
            if n==1:break
            i,j=max(((i,j)for i in range(n)for j in range(i+1,n)),key=lambda ij:abs(H[ij[0]][ij[1]]))
            v=H[i][j]
            if abs(v)<=tol:break
            u=(H[j][j]-H[i][i])/(2*v)
            t=(DD(1) if u>=0 else DD(-1))/(abs(u)+(1+u*u).sqrt())
            c=1/(1+t*t).sqrt(); ss=c*t
            ai,aj=H[i][i],H[j][j]
            H[i][i]=ai-t*v;H[j][j]=aj+t*v;H[i][j]=H[j][i]=DD(0)
            for k in range(n):
                if k not in(i,j):
                    u1,u2=H[k][i],H[k][j]
                    H[k][i]=H[i][k]=c*u1-ss*u2
                    H[k][j]=H[j][k]=ss*u1+c*u2
                u1,u2=U[k][i],U[k][j]
                U[k][i]=c*u1-ss*u2;U[k][j]=ss*u1+c*u2
        else: raise AssertionError('Jacobi iteration guard')
        order=sorted(range(n),key=lambda j:H[j][j])
        Q=[[rnd(F(U[i][j]),bits)for j in order]for i in range(n)]
        d=[rnd(F(H[j][j]),bits)*s for j in order]
    assert norm2(add(mm(tr(Q),Q),eye(n),-1)) <= p2(-2*bits+20)
    assert norm2(add(mm(mm(Q,diag(d)),tr(Q)),A,-1)) <= (s*p2(-bits+12))**2
    C['exact_eigenpair_residual_entries']+=n*n;C['exact_ordinary_orthogonality_entries']+=n*n
    return d,Q
def rsqrt(x,b=170):
    assert x>0
    with localcontext() as ctx:
        ctx.prec=int((b+70)*.302)+20
        return rnd(F(1/dc(x).sqrt()),b)
def invroot(A,b=170):
    d,Q=eig(A,b)
    assert min(d)>0
    B=mm(mm(Q,diag([rsqrt(x,b)for x in d])),tr(Q))
    B=[[rnd(x,b)for x in r]for r in B]
    assert inertia(B)==(len(A),0,0)
    assert norm2(add(mm(mm(B,A),B),eye(len(A)),-1)) < p2(-2*b+35)
    C['exact_small_inverse_root_entries']+=len(A)**2
    return B
def lowroot(FW,RL,b=155):
    """Actual short identity-plus-thin inverse root by retained small Gram."""
    s=len(FW);r=len(RL);G=mm(tr(FW),FW)
    if not r:return eye(s),Z(s,0),[]
    d,U=eig(G,b+20);idx=[i for i,x in enumerate(d)if x>p2(-70)]
    if not idx:
        B=eye(s);V=Z(s,0);T=[]
    else:
        V=mm(FW,sub(U,list(range(r)),idx));V=mm(V,diag([rsqrt(d[i],b+15)for i in idx]))
        V=[[rnd(x,b)for x in a]for a in V]
        actual=mm(mm(FW,RL),tr(FW))
        Ssmall=add(eye(len(idx)),mm(mm(tr(V),actual),V))
        T=add(invroot(Ssmall,b),eye(len(idx)),-1)
        B=add(eye(s),mm(mm(V,T),tr(V)))
    S=add(eye(s),mm(mm(FW,RL),tr(FW)))
    assert inertia(S)==(s,0,0)
    assert norm2(add(mm(mm(B,S),B),eye(s),-1))<p2(-55)
    C['actual_lowrank_inverse_root_cells']+=s*s
    return B,V,T
def columns(A,ix):return sub(A,list(range(len(A))),ix)
def ordcheck(A,ds,e):
    n=len(A);r=inertia(A)[0]
    assert sum(x>0 for x in ds)==r and all(x>=0 for x in ds)
    for j,d in enumerate(sorted((x for x in ds if x>0),reverse=True),1):
        assert inertia(add(A,sc(eye(n),d*(1+e)),-1))[0]<j
        assert inertia(add(A,sc(eye(n),d*(1-e)),-1))[0]>=j
        C['exact_relative_ordinals']+=1
def groups(ds,h):
    out=[]
    for i,d in enumerate(ds):
        if not out or d==0 and ds[out[-1][0]]>0 or ds[out[-1][0]]==0 and d>0 or (d>0 and ds[i-1]>0 and d>ds[i-1]*(1+h)):
            out.append([])
        out[-1].append(i)
    return out
def refcheck(A,ds,Q,h=p2(-12)):
    # Independent high-height reference, its actual residual certified exactly.
    n=len(ds);r=inertia(A)[0];l,V=eig(A,1200)
    l=[F(0)]*(n-r)+l[n-r:]
    assert norm2(add(mm(tr(Q),Q),eye(n),-1))<p2(-10)
    ordcheck(A,ds,p2(-8))
    # For exact reference, all kept clusters have gap much bigger than residual.
    # Check direct actual projector agreement of the two rounded factors.
    for G in groups(ds,h):
        if all(ds[j]==0 for j in G):pass
        else:
            for j in G: assert l[j]>0 and abs(ds[j]-l[j])<=p2(-7)*l[j]
        for j in G:
            for i in range(n):
                if i not in G:
                    assert abs(l[i]-l[j])>min([x for x in l if x>0]+[1])*p2(-15)
        Y=columns(Q,G);W=columns(V,G)
        assert norm2(add(mm(Y,tr(Y)),mm(W,tr(W)),-1))<=p2(-9)
        C['exact_matched_cluster_projector_cells']+=n*n
# Compact complex arithmetic with common magnitude mantissa in finite controls.
C.clear(); R.seed(7321105)
CZ=(F(0),F(0));CO=(F(1),F(0))
def ca(x,y):return (x[0]+y[0],x[1]+y[1])
def cs(x,y):return (x[0]-y[0],x[1]-y[1])
def cm(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def cj(x):return (x[0],-x[1])
def cn(x):return x[0]*x[0]+x[1]*x[1]
def ci(x):
    v=cn(x);assert v
    return (x[0]/v,-x[1]/v)
def cdv(x,y):return cm(x,ci(y))
def css(x,a):return (x[0]*a,x[1]*a)
def cmax(x):return max(abs(x[0]),abs(x[1]))
def cr(x,b=95):
    v=cmax(x)
    if not v:return CZ
    s=p2(lg(v)-b)
    return (round(x[0]/s)*s,round(x[1]/s)*s)
def cg(x,b=85):return tuple(rnd(t,b)for t in x)
def cp(x,k):
    if k<0:x=ci(x);k=-k
    y=CO
    while k:
        if k&1:y=cr(cm(y,x))
        x=cr(cm(x,x));k//=2
    return y
def fold(xs):
    a=CZ
    for v in xs:a=cr(ca(a,v))
    return a
def expbin(z):return lg(cmax(z)) if cmax(z)else -10**8
def exact_kern(src,w,t,v=None):
    total=CZ;lb=F(0)
    for s,a in zip(src,w):
        k=ci(cs(s,t));lbpart=cmax(a)/(2*cmax(cs(s,t)))
        if v is not None:k=cm(k,ci(cs(s,v)));lbpart/=2*cmax(cs(s,v))
        total=ca(total,cm(a,k));lb+=lbpart
    return total,lb
class CauchyBank:
    """Actual compact geometric moment bank; exact finite small tests use
       prefix/suffix moments shared by occupied target scale and a quadtree."""
    def __init__(self,src,w,h=25):
        self.src=src;self.w=w;self.h=h;self.cache={};self.bin=[expbin(s)for s in src]
        self.sorted=sorted(range(len(src)),key=lambda i:self.bin[i])
    def make(self,c0):
        if c0 in self.cache:return self.cache[c0]
        c=p2(c0);low=[i for i in self.sorted if self.bin[i]<c0-7];high=[i for i in self.sorted if self.bin[i]>c0+7]
        mid=[i for i in self.sorted if i not in set(low+high)]
        # finite-control prefix/suffix readout at this scale. Build bounded
        # normalized moments; each term and accumulation is actually rounded.
        ML=[CZ]*(2*self.h);MH=[CZ]*(2*self.h+1)
        for i in low:
            a=CO;s=css(self.src[i],1/c)
            for k in range(len(ML)):
                ML[k]=cr(ca(ML[k],cm(self.w[i],a)));a=cr(cm(a,s))
        for i in high:
            a=CO;s=ci(css(self.src[i],1/c))
            for k in range(len(MH)):
                MH[k]=cr(ca(MH[k],cm(self.w[i],a)));a=cr(cm(a,s))
        xx=[css(s,1/c)for s in self.src]
        def build(idx,p,r,depth=0):
            if not idx:return None
            M=[CZ]*(2*self.h)
            for i in idx:
                y=css(cs(xx[i],p),1/(2*r));a=CO
                assert cn(y)<=1
                for j in range(len(M)):M[j]=cr(ca(M[j],cm(self.w[i],a)));a=cr(cm(a,y))
            if len(idx)==1 or depth>=25:return (idx,p,r,M,[])
            kids=[]
            for a in range(2):
                for b in range(2):
                    ix=[i for i in idx if int(xx[i][0]>=p[0])==a and int(xx[i][1]>=p[1])==b]
                    pp=(p[0]+(1 if a else -1)*r/2,p[1]+(1 if b else -1)*r/2)
                    if ix:kids.append(build(ix,pp,r/2,depth+1))
            return (idx,p,r,M,kids)
        T=build(mid,CZ,F(256))
        self.cache[c0]=(c,ML,MH,T,xx,low,high)
        return self.cache[c0]
    def call(self,t,v=None):
        h=self.h; c0=expbin(t if cmax(t) else v)
        c,ML,MH,T,xx,lo,hi=self.make(c0)
        ts=css(t,1/c);vs=css(v,1/c) if v is not None else None
        def seq(a):
            p=[CO]
            for j in range(h-1):p.append(cr(cm(p[-1],a)))
            return p
        def apply(M,A,B=None,shift=0):
            if B is None:return fold(cm(M[i+shift],a)for i,a in enumerate(A))
            return fold(cm(M[i+j+shift],cm(a,b))for i,a in enumerate(A)for j,b in enumerate(B))
        z=CZ
        if lo:
            x=ci(ts);y=ci(vs)if vs is not None else None
            q=apply(ML,seq(x),seq(y)if y is not None else None)
            z=ca(z,cm(q,cm(x,y)if y is not None else css(x,-1)));C['compact_low_moment_calls']+=1
        if hi:
            q=apply(MH,seq(ts),seq(vs)if vs is not None else None,2 if vs is not None else 1)
            z=ca(z,q);C['compact_high_moment_calls']+=1
        def rec(N):
            if N is None:return CZ
            idx,p,r,M,kids=N
            if len(idx)==1:
                i=idx[0];q=ci(cs(xx[i],ts))
                if vs is not None:q=cm(q,ci(cs(xx[i],vs)))
                return cr(cm(self.w[i],q))
            a=cs(p,ts);b=cs(p,vs)if vs is not None else None
            if cn(a)>=(8*r)**2 and (b is None or cn(b)>=(8*r)**2):
                a=ci(a);b=ci(b)if b is not None else None
                A=seq(css(a,-2*r));B=seq(css(b,-2*r))if b is not None else None
                q=apply(M,A,B)
                C['compact_accepted_cells']+=1
                return cr(cm(q,cm(a,b)if b is not None else a))
            assert kids,('terminal cross guard',idx,p,r)
            return fold(rec(k)for k in kids)
        z=ca(z,rec(T));z=css(cr(z),1/c**(2 if v is not None else 1))
        exact,lb=exact_kern(self.src,self.w,t,v)
        assert cn(cs(z,exact))<=(p2(-32)*lb)**2
        C['exact_pair_kernel' if v is not None else 'exact_single_kernel']+=1
        return z

# Actual signed/complex single and paired kernel fixtures, extreme compact scales.
for typ in range(2):
    src=[];ww=[]
    for e in (-280,-180,-70,-2,0,1,80,170,290):
        for j in range(2):
            s=(p2(e)*F(17+j,16),p2(e)*F((j+1)*(typ-1),32))
            src.append(s);ww.append((p2(R.randrange(-260,261))*F(R.randrange(-7,8),8),p2(R.randrange(-260,261))*F(R.randrange(-7,8),8)))
    Bk=CauchyBank(src,ww)
    for e in (-220,-100,-2,0,1,66,200,300):
        t=(p2(e)*F(11,8),p2(e)*F(3,8));v=(p2(e)*F(5,4),-p2(e)*F(1,8))
        Bk.call(t);Bk.call(t,cj(t));Bk.call(t,v)

# Relative secular bisection. Exact Fraction comparator independently checks
# each reliable sign, and adversarial near-oracle errors exercise ambiguity.
def sec(in_d,w,t):
    p=sum((a/(d-t)for d,a in zip(in_d,w)if d>t),F(0))
    n=sum((a/(t-d)for d,a in zip(in_d,w)if d<t),F(0))
    assert t not in in_d
    return 1+p-n,1+p+n
def mat_rankone(d,z):
    return add(diag(d),[[a*b for b in z]for a in z])
def roots(d,z):
    w=[x*x for x in z];n=len(d);A=mat_rankone(d,z);tau=p2(-18);de=tau/128;out=[]
    for i in range(n):
        low=d[i]
        if low==0:
            s=sum((w[j]/d[j]for j in range(1,n)),F(0))
            low=min(d[1]/2,w[0]/(4*(1+2*s))) if n>1 else w[0]/4
        high=d[i+1] if i+1<n else d[-1]+sum(w)
        while high>low*(1+tau/4):
            if lg(high)-lg(low)>3:
                t=p2((lg(high)+lg(low))//2);C['log_exponent_bisections']+=1
            else:t=(high+low)/2;C['mantissa_bisections']+=1
            assert low<t<high
            assert min(abs(t-x)/max(t,x)for x in d)>tau/256
            f,s=sec(d,w,t)
            # Actual rounded oracle plus deliberate admissible bounded error.
            fh=rel(f,de.denominator.bit_length()+15)+R.choice((-1,0,1))*de*s/4
            assert abs(fh-f)<=de*s
            if abs(fh)<=2*de*s:
                a=8*de;tm=t*(1-a);tp=t*(1+a)
                if d[i]<tm<d[i+1] if i+1<n else d[i]<tm:assert sec(d,w,tm)[0]<=0
                if i+1==n or tp<d[i+1]:assert sec(d,w,tp)[0]>=0
                low=max(low,tm);high=min(high,tp);C['secular_ambiguous_stops']+=1;break
            assert (f>0)==(fh>0)
            if fh>0:high=t
            else:low=t
        out.append(rel((low+high)/2,80))
    ordcheck(A,out,p2(-14))
    return out

# Deterministic short trigonometric DFT nodes and weights, no native float.
def trig_table(M):
    with localcontext() as ctx:
        ctx.prec=75
        def atan(x):
            z=x;ss=z
            for k in range(1,100):z*=-x*x;ss+=z/(2*k+1)
            return ss
        pi=16*atan(DD(1)/5)-4*atan(DD(1)/239)
        vals=[]
        for j in range(M):
            x=2*pi*j/M;c=DD(1);s=x;a=DD(1);b=x
            for k in range(1,105):
                a*=-x*x/((2*k)*(2*k-1));c+=a
                b*=-x*x/((2*k)*(2*k+1));s+=b
            vals.append((rnd(F(c),80),rnd(F(s),80)))
        inv2pi=rnd(F(1/(2*pi)),80)
    H=M//2
    coeff=[]
    for z in vals:
        w=CZ;a=CO
        for k in range(H):
            if k%2==0:w=ca(w,css(a,F(2,k+1)*p2(-k)))
            a=cr(cm(a,cj(z)))
        coeff.append(css(w,F(1,M)))
    return vals,coeff,inv2pi
NODES,COEFF,INV2PI=trig_table(16)

def contour_panels(a,b,c,dist):
    # Rectangle CCW: bottom L->R, right bottom->top, top R->L, left top->bottom.
    # Split vertical segments until half length is safely smaller than
    # distance to all singularities (known for these certified small fixtures).
    out=[]
    def split(p,q,depth=0):
        mid=css(ca(p,q),F(1,2));dif=css(cs(q,p),F(1,2))
        guard=max(dist,abs(mid[1]))
        if cmax(dif)<=guard/8:
            out.append((mid,dif));return
        assert depth<50
        split(p,mid,depth+1);split(mid,q,depth+1)
    pts=[(a,-c),(b,-c),(b,c),(a,c),(a,-c)]
    for p,q in zip(pts,pts[1:]):split(p,q)
    return out
def ref_projection(A,ds,V,ix):
    Y=columns(V,ix);return mm(Y,tr(Y))

# Full projector assembly and compressed inside/outside output on finite cases.
def projector_control(d,z):
    n=len(d);A=mat_rankone(d,z);w=[x*x for x in z]
    l=roots(d,z);lr,Vr=eig(A,1200);assert min(lr)>0
    # Label groups of union poles and relative roots; zero pole not positive.
    events=sorted([(a,0,i)for i,a in enumerate(d)if a>0]+[(a,1,i)for i,a in enumerate(l)])
    GG=[];h=F(1,12)
    for row in events:
        if not GG or row[0]>GG[-1][-1][0]*(1+h):GG.append([])
        GG[-1].append(row)
    Qfull=Z(n,n);maps=[]
    for grp in GG:
        J=[i for a,t,i in grp if t==0];KK=[i for a,t,i in grp if t==1]
        if not KK:
            C['rootless_pole_groups']+=1;continue
        if not J:C['empty_inside_groups']+=1
        lo,hi=grp[0][0],grp[-1][0]
        a=lo*(1-h/8);b=hi*(1+h/8);scale=p2(lg(lo));vals=d+lr
        g0=min([abs(a-x)for x in vals]+[abs(b-x)for x in vals])/2
        assert g0>0
        # All true ordinal roots in this rectangle confirmed with actual inertia.
        assert inertia(add(A,sc(eye(n),a),-1))[0]-inertia(add(A,sc(eye(n),b),-1))[0]==len(KK)
        assert [j for j,x in enumerate(d)if a<x<b]==J
        # For modest finite fixtures use adaptive panels and exact dyadic DFT.
        panels=contour_panels(a,b,scale,g0)
        P=Z(n,n)
        for j in J:P[j][j]=F(1)
        features=[[]for _ in range(n)];Kblocks=[];saved=[]
        for p,r in panels:
            for node,qw in zip(NODES,COEFF):
                t=ca(p,css(cm(r,node),2))
                # True sample distance to pole/ref eigenvalues is at least g0.
                assert min(cn(cs((x,F(0)),t))for x in vals)>=g0*g0/4
                u=[css(ci(cs((x,F(0)),t)),zz)for x,zz in zip(d,z)]
                f=CO
                for uu,zz in zip(u,z):f=ca(f,css(uu,zz))
                gg=sum(cn(x)for x in u)
                # Fabs <= C(|f|+|t| g) using rational component norm upper/lower.
                major=F(1)+sum(ww/cmax(cs((x,F(0)),t))for x,ww in zip(d,w))
                assert major<=32*(cmax(f)+2*cmax(t)*gg)
                assert gg<=16*cmax(f)/g0
                # True rank-one resolvent identity on one exact cell:
                # (A-tI)(R_D-u u^T/f)=I, checked on representative column.
                if len(saved)%16==0:
                    j=(len(saved)*7)%n
                    vec=[css(ci(cs((d[j],F(0)),t)),F(i==j))for i in range(n)]
                    vec=[cs(v,cdv(cm(uu,u[j]),f))for v,uu in zip(vec,u)]
                    for i in range(n):
                        s=CZ
                        for k in range(n):s=ca(s,cm((A[i][k]-(t[0] if i==k else 0),-t[1] if i==k else 0),vec[k]))
                        assert s==(F(i==j),F(0))
                    C['exact_shifted_resolvent_columns']+=1
                # Compact inverse norm and quadrature coefficient; literal
                # short dyadic normalized sample rows used by finite controls.
                with localcontext() as ctx:
                    ctx.prec=110
                    gscale=rel(F(1/dc(gg).sqrt()),100)
                assert abs(gscale*gscale*gg-1)<p2(-90)
                uh=[cg(css(x,gscale),80)for x in u]
                omega=cm(cm(r,qw),(F(0),-INV2PI))
                be=cg(css(cdv(omega,f),gg),80)
                assert cmax(be)<4
                for i,vv in enumerate(uh):
                    features[i].extend(vv)
                B2=[[be[0],-be[1]],[-be[1],-be[0]]];Kblocks.append(B2)
                for i in range(n):
                    for j in range(n):
                        P[i][j]+=sum(uh[i][aa]*B2[aa][bb]*uh[j][bb]for aa in range(2)for bb in range(2))
                saved.append((t,gscale,uh,be))
                C['actual_contour_samples']+=1
        Pr=ref_projection(A,lr,Vr,KK)
        assert norm2(add(P,Pr,-1))<p2(-12),(d,z,J,KK,float(norm2(add(P,Pr,-1))))
        C['exact_projector_cells']+=n*n
        # Actual paired Cauchy Gram of selected sample features, both bilinear
        # and conjugate. These finite queries validate the same compact
        # formula; full small projector reference validates all samples.
        idx=list(range(0,len(saved),max(1,len(saved)//4)))[:4]
        Bk=CauchyBank([(x,F(0))for x in d],[(x,F(0))for x in w])
        for i in idx:
            ti,si,ui,_=saved[i]
            for j in idx:
                tj,sj,uj,_=saved[j]
                for con in (False,True):
                    val=css(Bk.call(ti,cj(tj)if con else tj),si*sj)
                    exact=CZ
                    for x,y in zip(ui,uj):exact=ca(exact,cm(x,cj(y)if con else y))
                    assert cn(cs(val,exact))<p2(-54)
                    C['normalized_pair_gram_cells']+=1
        # Finite checker uses the equivalent small ROW Gram to propose retained
        # bases (n tiny), then verifies the literal coefficient expression
        # F_out C for its outside frame and active cut. Production uses F^T F.
        Iout=[i for i in range(n)if i not in J]
        def side(ix):
            if not ix:return [],[],[]
            F0=[features[i]for i in ix];G=mm(F0,tr(F0))
            ev,U=eig(G,155);sel=[j for j,x in enumerate(ev)if x>p2(-24)]
            rest=[j for j,x in enumerate(ev)if j not in sel]
            Z0=columns(U,sel)
            if sel:
                C0=mm(mm(tr(F0),Z0),diag([1/ev[j]for j in sel]))
                C0=[[rnd(x,110)for x in r]for r in C0]
                ZZ=mm(F0,C0)
                assert norm2(add(ZZ,Z0,-1))<p2(-75)
                C['represented_outside_coefficient_cells']+=len(ix)*len(sel)
            else:C0=[];ZZ=Z(len(ix),0)
            return ZZ,C0,columns(U,rest)
        Zi,Ci,Ji=side(J);Zo,Co,Jo=side(Iout)
        ni=len(Zi[0])if Zi else 0;no=len(Zo[0])if Zo else 0
        ri=len(Ji[0])if Ji else 0;Zbig=Z(n,ni+no);Unt=Z(n,ri)
        for q,i in enumerate(J):
            for j in range(ni):Zbig[i][j]=Zi[q][j]
            for j in range(ri):Unt[i][j]=Ji[q][j]
        for q,i in enumerate(Iout):
            for j in range(no):Zbig[i][ni+j]=Zo[q][j]
        if ni+no:
            Small=mm(mm(tr(Zbig),P),Zbig);e,U=eig(Small,150)
            ix=[i for i,x in enumerate(e)if x>F(1,2)];Qsel=columns(U,ix)
            assert all(abs(x-F(1,2))>F(1,4)for x in e)
            Act=mm(Zbig,Qsel)
        else:ix=[];Qsel=[];Act=Z(n,0)
        assert len(ix)+ri==len(KK)
        Y=[a+b for a,b in zip(Unt,Act)]
        assert norm2(add(mm(tr(Y),Y),eye(len(KK)),-1))<p2(-32)
        assert norm2(add(mm(Y,tr(Y)),Pr,-1))<p2(-12)
        for i in range(n):
            for j,k in enumerate(KK):Qfull[i][k]=Y[i][j]
        maps.append((J,KK,Unt,Zi,Co,Qsel,ni,features,ri))
        C['actual_inside_outside_clusters']+=1
    assert norm2(add(mm(tr(Qfull),Qfull),eye(n),-1))<p2(-9)
    # Verify both global whole-feature-minus-local actions with exact
    # rational contractions of the actual finite sample row bank.
    for _ in range(2):
        x=[F(R.randrange(-8,9),9)for _ in range(n)]
        out=[F(0)]*n
        tx=[F(0)]*n
        for J,KK,Unt,Zi,Co,Qsel,ni,F0,ri in maps:
            q=[x[i]for i in KK]
            Yloc=mv(Unt,q[:ri])
            for i,t in enumerate(Yloc):out[i]+=t
            if Qsel:
                aa=mv(Qsel,q[ri:])
                if ni:
                    for i,t in zip(J,mv(Zi,aa[:ni])):out[i]+=t
                if Co:
                    coeff=mv(Co,aa[ni:])
                    vals=mv(F0,coeff)
                    for i in range(n):out[i]+=vals[i]
                    for i in J:out[i]-=vals[i]
            # transpose same literal components
            qout=mv(tr(Unt),x)if ri else []
            if Qsel:
                aa=mv(tr(Zi),[x[i]for i in J])if ni else []
                if Co:
                    grams=mv(tr(F0),x)
                    if J:
                        subg=mv(tr([F0[i]for i in J]),[x[i]for i in J]);grams=[a-b for a,b in zip(grams,subg)]
                    aa+=mv(tr(Co),grams)
                qout+=mv(tr(Qsel),aa)
            for i,t in zip(KK,qout):tx[i]=t
        assert out==mv(Qfull,x) and tx==mv(tr(Qfull),x)
        C['literal_global_both_actions']+=2*n
    C['full_active_spectrum_cases']+=1

# Small cases with extreme compact scales, near-coincident poles, and roots
# numerically indistinguishable from their pole at relative precision.
cases=[
 ([p2(-190),p2(-189),F(1),F(1)+p2(-160),p2(160)], [p2(-95),p2(-130),p2(-20),p2(100),p2(100)]),
 ([F(0),p2(-130),F(2),p2(140)], [p2(-100),p2(20),p2(-30),p2(95)]),
 ([p2(-80),F(1),F(2),F(4),p2(90)], [p2(60),p2(-40),p2(-30),p2(-20),p2(100)]),
 ([F(1),F(2),F(5)], [F(1,2),F(1,4),F(3,4)])]
for d,z in cases:
    projector_control(d,z)
    print("case done", C["full_active_spectrum_cases"], file=__import__("sys").stderr, flush=True)
# Exact equal-pole Householder grouped reduction (3-4-5 and zeros).
for a,b in ((3,4),(-3,4),(0,5),(5,0)):
    z=[F(a),F(b),F(1)];d=[F(2),F(2),F(5)]
    # 2x2 rational orthogonal sends group to (5,0).
    Q=[[F(a,5),F(-b,5),F(0)],[F(b,5),F(a,5),F(0)],[F(0),F(0),F(1)]]
    assert mm(tr(Q),Q)==eye(3)
    assert mm(mm(tr(Q),mat_rankone(d,z)),Q)==mat_rankone(d,[F(5),F(0),F(1)])
    C['exact_duplicate_pole_rotations']+=1
print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
