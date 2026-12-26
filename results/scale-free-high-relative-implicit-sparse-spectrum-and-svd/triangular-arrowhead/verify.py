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
C.clear();R.seed(526691)
# In the exact rational test chart the pair columns have norm sqrt(2), not
# normalized; their unequal opposing arrow couplings differ by factor two.
# This still gives identical s and physical resolvent by the exact similarity.
def setup(a,z):
    n=len(a);B=diag(a)+[z[:]];T=Z(2*n+1,2*n+1);Fchart=Z(2*n+1,2*n+1);p=[];cl=[];crr=[]
    for i in range(n+1):
        for j in range(n):T[i][n+1+j]=T[n+1+j][i]=B[i][j]
    for i,x in enumerate(a):
        if x:
            sg=1 if x>0 else -1
            Fchart[i][2*i]=Fchart[i][2*i+1]=F(1)
            Fchart[n+1+i][2*i]=F(sg);Fchart[n+1+i][2*i+1]=F(-sg)
            p.extend([abs(x),-abs(x)]);cl.extend([sg*z[i]/2,-sg*z[i]/2]);crr.extend([sg*z[i],-sg*z[i]])
        else:
            Fchart[i][2*i]=F(1);Fchart[n+1+i][2*i+1]=F(1)
            p.extend([F(0),F(0)]);cl.extend([F(0),z[i]]);crr.extend([F(0),z[i]])
    Fchart[n][-1]=F(1);Fi=inv(Fchart);T0=diag(p+[F(0)])
    for i in range(2*n):T0[i][-1]=cl[i];T0[-1][i]=crr[i]
    assert mm(mm(Fi,T),Fchart)==T0
    C['exact_signed_dilation_cells']+=(2*n+1)**2
    return B,T,Fchart,Fi,p,cl,crr,T0
def response(a,z,p,cl,crr,zz):
    L=[css(ci(cs((x,F(0)),zz)),-y)for x,y in zip(p,cl)]+[CO]
    Rr=[css(ci(cs((x,F(0)),zz)),-y)for x,y in zip(p,crr)]+[CO]
    s=css(zz,-1)
    for x,y in zip(L[:-1],crr):s=ca(s,css(x,y))
    z2=cm(zz,zz);f=CO
    for x,y in zip(a,z):f=ca(f,css(ci(cs((x*x,F(0)),z2)),y*y))
    assert s==css(cm(zz,f),-1)
    C['exact_scalar_schur_square']+=1
    return L,Rr,s
def cmat_realprod(A,B):
    return [[__import__('functools').reduce(ca,(css(z,a)for a,z in zip(row,col)),CZ)for col in zip(*B)]for row in A]
def cmat_prodre(A,B):return tr(cmat_realprod(tr(B),tr(A)))
def circle_proj(a,z,B,T,Fc,Fi,p,cl,crr,T0,center,radius,refP):
    # finite reference uses a circle with a verified relative margin. Main
    # compiler uses rectangle panels to handle arbitrary small cut margins.
    M=72;nodes,_,invpi=trig_table(M);N=len(T);Pt=Z(N,N)
    ix=[j for j,x in enumerate(p)if abs(x-center)<radius]
    E=Z(N,N)
    for j in ix:E[j][j]=F(1)
    P0=mm(mm(Fc,E),Fi)
    for ni,node in enumerate(nodes):
        lam=ca((center,F(0)),css(node,radius))
        L,Rr,s=response(a,z,p,cl,crr,lam)
        if ni%9==0:
            # check (T0-zI)^-1 exact Schur column
            j=ni%N
            vc=[css(ci(cs((p[i],F(0)),lam)),F(i==j))for i in range(N-1)]+[CZ] if j<N-1 else [CZ]*N
            vc=[ca(v,cdv(cm(uu,Rr[j]),s))for v,uu in zip(vc,L)]
            for i in range(N):
                val=CZ
                for k in range(N):val=ca(val,cm((T0[i][k]-(lam[0] if i==k else 0),-lam[1] if i==k else 0),vc[k]))
                assert val==(F(i==j),F(0))
            C['exact_dilation_resolvent_columns']+=1
        # minus contour factor radius*exp(i theta)/M, base pole projector
        # (center zero axis lies out), rational short proposal.
        wv=css(node,-radius/F(M))
        # Transform both source and counterpart into physical chart exactly.
        ul=[sum((Fc[i][j]*L[j][0]for j in range(N)),F(0))for i in range(N)]
        ui=[sum((Fc[i][j]*L[j][1]for j in range(N)),F(0))for i in range(N)]
        vl=[sum((Rr[j][0]*Fi[j][i]for j in range(N)),F(0))for i in range(N)]
        vi=[sum((Rr[j][1]*Fi[j][i]for j in range(N)),F(0))for i in range(N)]
        fac=cdv(wv,s)
        for i in range(N):
            for j in range(N):
                Pt[i][j]+=rnd(cm(fac,cm((ul[i],ui[i]),(vl[j],vi[j])))[0],110)
        C['actual_paired_circle_samples']+=1
    P=add(P0,Pt);P=sc(add(P,tr(P)),F(1,2))
    assert norm2(add(P,refP,-1))<p2(-16)
    C['exact_paired_cluster_projector_cells']+=N*N
    return P
cases=[
 ([p2(-130),p2(0),p2(140)],[p2(-120),p2(30),p2(120)]),
 ([F(0),p2(-80),p2(100)],[p2(-70),p2(15),p2(140)]),
 ([-F(3,4),F(2),F(0)],[F(1,4),F(-2,3),F(5,8)]),
 ([F(0),F(1),F(0),F(3)],[F(0),F(1),F(0),F(2)])]
for a,z in cases:
    B,T,Fc,Fi,p,cl,crr,T0=setup(a,z);n=len(a);N=len(T)
    A=mm(tr(B),B);rank=inertia(A)[0]
    ev,Q=eig(T,1200);ls=ev[-rank:] if rank else []
    ordcheck(A,[F(0)]*(n-rank)+[x*x for x in ls],p2(-40))
    # Positive dilation half projectors/paired equations with independent
    # rational residual guard on high-height reference.
    UV=columns(Q,list(range(N-rank,N))) if rank else Z(N,0)
    if rank:
        UL=UV[:n+1];VR=UV[n+1:]
        assert norm2(add(sc(mm(tr(UL),UL),2),eye(rank),-1))<p2(-300)
        assert norm2(add(sc(mm(tr(VR),VR),2),eye(rank),-1))<p2(-300)
        Dls=diag(ls)
        assert norm2(add(mm(B,VR),mm(UL,Dls),-1))<p2(-300)
        C['exact_matched_half_gram_cells']+=2*rank*rank
    # Find well-isolated test root(s) with circle radius separated from all
    # poles/eigenvalues; no need to test every root in the short companion.
    tested=0
    for j in range(N-rank,N):
        t=ev[j]
        if min([abs(t-ev[k])for k in range(N)if k!=j]+[t])<t/2:continue
        X=columns(Q,[j]);Pr=mm(X,tr(X))
        choices=[t*F(i,256)for i in range(32,65)]
        rad=max(choices,key=lambda r:min(abs(abs(x-t)-r)for x in p+ev))
        assert min(abs(abs(x-t)-rad)for x in ev)>t/16
        PP=circle_proj(a,z,B,T,Fc,Fi,p,cl,crr,T0,t,rad,Pr)
        # Ordinary 1-root projector yields a matched full positive frame,
        # not independently rounded U,V.
        ll,W=eig(PP,150);assert ll[-1]>F(3,4) and ll[-2]<F(1,4)
        Y=columns(W,[N-1]);assert norm2(add(mm(Y,tr(Y)),Pr,-1))<p2(-15)
        assert abs(2*sum(row[0]**2 for row in Y[:n+1])-1)<p2(-6)
        assert abs(2*sum(row[0]**2 for row in Y[n+1:])-1)<p2(-6)
        C['actual_paired_selected_vectors']+=1;tested+=1
        if tested>=2:break
    C['actual_triangular_arrowhead_cases']+=1
print(json.dumps(dict(sorted(C.items())),indent=2,sort_keys=True))
