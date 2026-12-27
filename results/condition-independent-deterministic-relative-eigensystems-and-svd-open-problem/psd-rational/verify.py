#!/usr/bin/env python3
"""Exact Gaussian-rational checks of actual filters, orthogonal banks and reconstruction.

The production power 100 L/theta is a conservative uniform bound; the
full physical cases below use smaller powers only after literal certification
of the required actual bank spectral bounds on their known spectra in §2.
Small physical powers are independently compared with actual matrix (3).
All subsequent greedy pivots, global projections, metric rotations and
Loewner tests operate on the actual entry matrices, not eigenvalue data.
"""
from sympy.polys.domains import QQ_I as K, QQ
import json
from itertools import permutations
from math import prod

counts={k:0 for k in ('scalar_sign_exponent','actual_complex_rotations','actual_real_rotations','integer_inertia_pivots','inertia_spectra','char_coeff','relative_scale','local_cuts','step_cells','taper_cells','actual_matrix_sign','greedy_pivots','raw_orthogonality','weighted_leakage','weighted_triangular','physical_pinching','metric_rotations','actual_cell_decrease','final_loewner','kernel_vectors','tie_or_zero','height_cells')}
height={'max_numerator_bits':0,'max_denominator_bits':0}

def z(x=0): return K(QQ(x),0)
def cj(x): return K(x.x,-x.y)
def rr(x): assert not x.y; return x.x
def sq(x): return rr(x*cj(x))
def eye(n): return [[z(int(i==j)) for j in range(n)] for i in range(n)]
def dg(a): return [[z(a[i]) if i==j else z() for j in range(len(a))] for i in range(len(a))]
def star(A): return [list(map(cj,c)) for c in zip(*A)]
def add(A,B): return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(c,A): return [[z(c)*x for x in a] for a in A]
def sub(A,B): return add(A,sc(-1,B))
def mul(A,B): return [[sum((x*y for x,y in zip(a,b)),z())for b in zip(*B)]for a in A]
def zero(A): return all(not x for a in A for x in a)
def tr(A): return sum((A[i][i] for i in range(len(A))),z())
def powmat(A,d):
    B=eye(len(A))
    while d:
        if d&1: B=mul(B,A)
        d//=2
        if d: A=mul(A,A)
    return B
def select(A,ix): return [[a[i] for i in ix] for a in A]
def col(A,i): return [[a[i]]for a in A]
def cat(cols,n): return [[B[i][0] for B in cols]for i in range(n)]
def dot(a,b): return mul(star(a),b)[0][0]
def norm2(a): return rr(dot(a,a))
def ht(*A_list):
    for A in A_list:
        for a in A:
            for x in a:
                for q in (x.x,x.y):
                    height['max_numerator_bits']=max(height['max_numerator_bits'],abs(q.numerator).bit_length())
                    height['max_denominator_bits']=max(height['max_denominator_bits'],q.denominator.bit_length())
                    counts['height_cells']+=1
def coeffs(vals):
    e=[QQ.one]+[QQ.zero]*len(vals)
    for v in vals:
        for i in reversed(range(1,len(e))): e[i]+=v*e[i-1]
    return e
def actual_coeffs(H):
    n=len(H); e=[QQ.one]; A=eye(n); ts=[]
    for j in range(1,n+1):
        A=mul(A,H); ts.append(rr(tr(A)))
        e.append(sum(((-1)**(k-1)*e[j-k]*ts[k-1] for k in range(1,j+1)),QQ.zero)/j)
    return e
def inv(A):
    n=len(A); T=[a[:]+b[:] for a,b in zip(A,eye(n))]
    for j in range(n):
        p=next(i for i in range(j,n) if T[i][j]); T[j],T[p]=T[p],T[j]
        v=T[j][j]; T[j]=[x/v for x in T[j]]
        for i in range(n):
            if i!=j:
                v=T[i][j]; T[i]=[x-v*y for x,y in zip(T[i],T[j])]
    return [a[n:] for a in T]
def inv_char(A):
    n=len(A); e=actual_coeffs(A)
    assert e[n]
    C=eye(n)
    for j in range(1,n):
        C=add(mul(A,C),sc((-1)**j*e[j],eye(n)))
    B=sc((-1)**(n+1)/e[n],C)
    assert mul(A,B)==eye(n)
    counts['char_coeff']+=n
    return B
def proj(B,n):
    if not B[0]: return sc(0,eye(n))
    return mul(mul(B,inv(mul(star(B),B))),star(B))
def integer_matrix(A):
    D=prod(v.denominator for row in A for x in row for v in (x.x,x.y))
    return sc(D,A)
def inertia(A):
    B=integer_matrix(A); Delta=QQ.one; pos=neg=zer=0
    while B:
        assert B==star(B)
        n=len(B); p=next((i for i in range(n)if rr(B[i][i])),None)
        if p is not None:
            v=rr(B[p][p]); s=v/Delta; pos+=int(s>0); neg+=int(s<0)
            ix=[i for i in range(n)if i!=p]
            C=[[(z(v)*B[i][j]-B[i][p]*B[p][j])/z(Delta) for j in ix]for i in ix]
            Delta=v
        else:
            pair=next(((i,j)for i in range(n)for j in range(i+1,n)if B[i][j]),None)
            if pair is None: zer+=n; break
            p,q=pair; det=-sq(B[p][q]); ix=[i for i in range(n)if i not in pair]
            # all diagonal entries zero: adj C offdiagonal = -B[p][q].
            C=[[(z(det)*B[i][j]+B[i][p]*B[p][q]*B[q][j]+B[i][q]*B[q][p]*B[p][j])/z(Delta**2) for j in ix]for i in ix]
            Delta=det/Delta; pos+=1; neg+=1
        assert Delta.denominator==1
        assert all(x.x.denominator==x.y.denominator==1 for a in C for x in a)
        counts['integer_inertia_pivots']+=1; B=C
    return (pos,neg,zer)
def psd(A):
    # Direct exact rational Schur PSD test (no enormous common denominator).
    assert A==star(A); A=[a[:] for a in A]; n=len(A)
    for k in range(n):
        d=rr(A[k][k]); assert d>=0
        if not d: assert all(not A[i][k]for i in range(k+1,n))
        else:
            for i in range(k+1,n):
                for j in range(k+1,n): A[i][j]-=A[i][k]*A[k][j]/z(d)
    return True
def unitrot(n,i,j,t,phase):
    G=eye(n); c=z((1-t*t)/(1+t*t)); s=z(2*t/(1+t*t))
    G[i][i]=G[j][j]=c; G[i][j]=-s*cj(phase); G[j][i]=s*phase
    assert mul(star(G),G)==eye(n); return G
def basis(n,cf):
    U=eye(n); ph=K(QQ(3,5),QQ(4,5)) if cf else z(1)
    for i in range(n-1): U=mul(U,unitrot(n,i,i+1,QQ(i+1,i+5),ph))
    if n>=3: U=mul(U,unitrot(n,0,n-1,QQ(1,7),ph))
    return U
def orth_res(b,orig,n):
    if not orig:return b
    return sub(b,mul(proj(cat(orig,n),n),b))
def greedy(M,m):
    n=len(M); selected=[]; local=[]; used=[]
    for j in range(m):
        p=proj(cat(selected,n),n); Z=sub(M,mul(p,M))
        choices=[i for i in range(n)if i not in used]
        i=max(choices,key=lambda l:norm2(col(Z,l)))
        v=col(Z,i); selected.append(col(M,i)); local.append(v); used.append(i)
        assert norm2(v)>0
        assert all(not dot(w,v) for w in local[:-1])
        counts['greedy_pivots']+=1; counts['raw_orthogonality']+=j
    return local
def scales(A,a):
    n=len(A); r=sum(x>0 for x in a); e=actual_coeffs(A)
    assert e==coeffs(a); counts['char_coeff']+=n
    if not r:return [],[]
    th=QQ(1,100*n); xs=[]
    for j in range(1,r+1):
        u=e[j]/e[j-1]; assert a[j-1]/j<=u<=(n-j+1)*a[j-1]
        l=u/n; h=n*u
        while h>(1+th)*l:
            x=(l+h)/2; v=inertia(sub(A,sc(x,eye(n))))
            assert v==(sum(y>x for y in a),sum(y<x for y in a),sum(y==x for y in a))
            counts['inertia_spectra']+=1
            if v[0]>=j:l=x
            else:h=x
        xs.append(l)
    xs=sorted(xs,reverse=True)
    for i,x in enumerate(xs):
        assert x<=a[i]<=(1+th)*x; counts['relative_scale']+=1
    groups=[]; i=0
    for j in range(r):
        if j==r-1 or xs[j]>=(1+10*th)*xs[j+1]:
            s=xs[j]; lo=(1-4*th)*s; hi=(1+5*th)*xs[i]
            assert all(s<=a[k]<=2*s for k in range(i,j+1))
            for k,v in enumerate(a):
                for x in [lo,hi]:
                    assert abs(v/(v+s)-x/(x+s))>=th/10; counts['local_cuts']+=1
                assert (lo<v<hi)==(i<=k<=j)
            groups.append((i,j,s,lo,hi)); i=j+1
    return xs,groups
def step(l,c,Kp):
    zz=l-c
    a=(1+zz)**Kp; b=(1-zz)**Kp
    return a/(a+b)
def fvals(a,g,Kp):
    i,j,s,lo,hi=g
    fs=[x/(x+s) for x in a]; cl=lo/(lo+s); ch=hi/(hi+s)
    p=[step(x,cl,Kp)for x in fs]; q=[step(x,ch,Kp)for x in fs]
    return fs,p,q,[x*(1-x)*y*(1-v)for x,y,v in zip(fs,p,q)]
def physical_step(F,c,Kp):
    n=len(F); Z=sub(F,sc(c,eye(n)))
    B=powmat(add(eye(n),Z),Kp); D=powmat(sub(eye(n),Z),Kp)
    return mul(B,inv_char(add(B,D)))
def makebank(A,U,a,g,Kp):
    fs,p,q,f=fvals(a,g,Kp); i,j,s,lo,hi=g
    F=mul(A,inv_char(add(A,sc(s,eye(len(A))))))
    assert F==mul(mul(U,dg(fs)),star(U))
    # Literal matrix sign identities at small powers as a check independent
    # of the spectral shortcut used for the heavy physical banks.
    for cc in [lo/(lo+s),hi/(hi+s)]:
        P=physical_step(F,cc,4)
        assert P==mul(mul(U,dg([step(x,cc,4)for x in fs])),star(U))
        counts['actual_matrix_sign']+=len(A)**2
    M=mul(mul(U,dg(f)),star(U)); ht(M)
    return M,p,q,f
def dyroot(x,bits=60):
    assert x>=0
    d=1<<bits; l=0; h=32*d
    assert QQ(h*h,d*d)>=x
    while h-l>1:
        m=(h+l)//2
        if QQ(m*m,d*d)<=x: l=m
        else:h=m
    return QQ(l,d)
def roundq(x,bits=42):
    d=1<<bits
    return QQ((x.numerator*d)//x.denominator,d)
def local_finish(A,vs,s,eps):
    n=len(A); m=len(vs); W=cat(vs,n); g=[norm2(v)for v in vs]
    H=mul(mul(star(W),A),W); zeta=eps/100
    def cells(H):
        return [(sq(H[j][i])/(g[i]*g[j]*s*s),i,j) for i in range(m)for j in range(i+1,m)]
    it=0
    while m>1:
        cc=cells(H); J=2*sum(x for x,_,_ in cc)
        if J<=zeta*zeta:break
        v,i,j=max(cc); assert v>0
        mval=dyroot(v)
        raw=H[j][i]/z(s); phase=raw/z(dyroot(sq(raw)))
        d0=rr(H[j][j])/g[j]/s-rr(H[i][i])/g[i]/s
        p=(-1 if d0>=0 else 1)*2*mval/(abs(d0)+dyroot(d0*d0+4*v))
        rho=g[j]/g[i]
        ww=phase*z(p/((1+dyroot(1+p*p))*dyroot(rho)))
        w=K(roundq(ww.x),roundq(ww.y))
        den=1+rho*sq(w); R=eye(m)
        R[i][i]=R[j][j]=z((1-rho*sq(w))/den)
        R[i][j]=-z(2*rho/den)*cj(w); R[j][i]=z(2/den)*w
        assert mul(mul(star(R),dg(g)),R)==dg(g)
        H=mul(mul(star(R),H),R); W=mul(W,R)
        assert mul(star(W),W)==dg(g)
        assert sq(H[j][i])/(g[i]*g[j]*s*s)<=v/4
        Jnew=2*sum(x for x,_,_ in cells(H))
        assert Jnew<=J-QQ(3,2)*v
        counts['metric_rotations']+=1; counts['actual_cell_decrease']+=1; counts['actual_complex_rotations' if w.y else 'actual_real_rotations']+=1; it+=1
        assert it<10000
    assert H==mul(mul(star(W),A),W)
    ht(H,W)
    return [col(W,i)for i in range(m)]
# Independent exact rank and inertia cells, including genuine 2x2 pivots
# and a nontrivial Schur update with a zero diagonal block.
for z0 in [K(2,1),K(3,-2),z(1)]:
    A=[[z(),z0],[cj(z0),z()]]
    assert inertia(A)==(1,1,0); counts['inertia_spectra']+=1
    B=[[z(),z0,z(2)],[cj(z0),z(),K(0,1)],[z(2),K(0,-1),z()]]
    C=[row[:2]for row in B[:2]]
    S=sub([[B[2][2]]],mul(mul([[B[2][0],B[2][1]]],inv(C)),[[B[0][2]],[B[1][2]]]))
    e=rr(S[0][0]); assert inertia(B)==(1+int(e>0),1+int(e<0),int(not e))
    counts['inertia_spectra']+=1
# Median/bisection/group-local cuts over close and repeated spectral profiles,
# including spectra with exact zeros and arbitrarily large scale separation.
profiles=[[3,3,3,0],[QQ(103,100),1,QQ(97,100)],[2**80,2**80-1,1,QQ(1,2**70),0],
          [2**80,1,0],[1,1,1,1],[QQ(1,2**130),0,0],[2**120,QQ(1,2**120)]]
for a0 in profiles:
    a=sorted(map(QQ,a0),reverse=True); n=len(a)
    for cf in [0,1]:
        U=basis(n,cf); A=mul(mul(U,dg(a)),star(U))
        e,groups=scales(A,a)
        if len(set(a))<n or not a[-1]:counts['tie_or_zero']+=1
        for g in groups:
            fs,p,q,f=fvals(a,g,8)
            assert all(0<=x<=1 for x in p+q)
            counts['step_cells']+=len(a)*2
            i,j,s,lo,hi=g
            for k,v in enumerate(a):
                if not v: assert not f[k]
                else: assert 0<=f[k]<=min(v/s,s/v)
                counts['taper_cells']+=1
# Exact scalar step tests: shortest squared power meeting the exact
# threshold, explicitly bounded by the production power from §2.
for n0 in (2,3,7):
    th=QQ(1,100*n0)
    for z0 in (th/10,th/5,QQ(1,4)):
        t0=QQ(1,8)/(10**5*n0**3); u0=t0/(64*n0*n0*2**n0)
        L=1
        while QQ(1,2**L)>u0/2:L+=1
        cap=1
        while cap<100*L/th:cap*=2
        ratio=(1-z0)/(1+z0); a,b=ratio.numerator,ratio.denominator
        k=1
        while a*u0.denominator>b*u0.numerator:
            a*=a;b*=b;k*=2
        assert k<=cap
        counts['scalar_sign_exponent']+=1
# Full physical pipeline on noncommuting real/complex rational matrices.
# Short powers give strict actual taper guard on these widely separated groups;
# the proof supplies an unconditional larger K for arbitrarily close cuts.
eps=QQ(1,8)
full_cases=[([2**10,1,0],0),([2**10,1,1],1),([2**10+7,2**10,1],0),([1,1,0],1)]
for a0,cf in full_cases:
    a=sorted(map(QQ,a0),reverse=True); n=len(a); r=sum(x>0 for x in a); U=basis(n,cf)
    A=mul(mul(U,dg(a)),star(U)); xs,groups=scales(A,a)
    t=eps/(10**5*n**3); u=t/(64*n*n*2**n)
    banks=[]; group_s=[]
    for g in groups:
        i,j,s,lo,hi=g
        # Exact adaptive local test, only for this known-spectrum fixture:
        # choose a smaller power iff every actual theorem guard is certified.
        power=8
        while True:
            fs,p,q,f=fvals(a,g,power)
            ok=all(QQ(1,8)<=f[k]<=QQ(1,4) for k in range(i,j+1))
            for h in groups:
                if h==g:continue
                ii,jj,ss,_,_=h; rw=min(ss/s,s/ss)
                ok=ok and all(f[k]<=2*u*rw for k in range(ii,jj+1))
            if ok:break
            power*=2
            assert power<=4096
        M,p,q,f=makebank(A,U,a,g,power)
        vs=greedy(M,j-i+1)
        for v in vs: assert QQ(1,64*n)<=norm2(v)<=QQ(1,16)
        for h in groups:
            if h==g:continue
            ii,jj,ss,_,_=h; rw=min(ss/s,s/ss)
            leak=sum((sq(dot(col(U,k),v))/norm2(v)for k in range(ii,jj+1)for v in vs),QQ.zero)
            assert leak<=(t*rw)**2; counts['weighted_leakage']+=1
        banks+=vs; group_s += [s]*len(vs)
    # Global rational orthogonalization on fixed original banks.
    global_q=[]
    for i,v in enumerate(banks):
        q=orth_res(v,banks[:i],n); assert norm2(q)>0
        for k,w in enumerate(global_q):
            assert not dot(w,q)
            rw=min(group_s[k]/group_s[i],group_s[i]/group_s[k])
            assert sq(dot(w,v))/(norm2(v)*norm2(w))<=(8*t*rw)**2
            counts['weighted_triangular']+=1
        assert norm2(q)/norm2(v)>=(1-t)**2
        while norm2(q)<1:q=sc(2,q)
        assert 1<=norm2(q)<=4; global_q.append(q)
    beta=40*n*t
    pin=sc(0,eye(n))
    for g in groups:
        i,j,s,lo,hi=g; W=cat(global_q[i:j+1],n); P=proj(W,n)
        pin=add(pin,mul(mul(P,A),P))
        assert psd(sub(mul(mul(P,A),P),sc(s/2,P)))
        assert psd(sub(sc(4*s,P),mul(mul(P,A),P)))
    assert psd(sub(A,sc((1-beta)/(1+beta),pin)))
    assert psd(sub(sc((1+beta)/(1-beta),pin),A))
    counts['physical_pinching']+=2*n*n
    final=[]
    for g in groups:
        i,j,s,lo,hi=g; final+=local_finish(A,global_q[i:j+1],s,eps)
    # Add original physical exact kernel projector columns as in §4.
    if r<n:
        e=actual_coeffs(A); P=eye(n)
        for j in range(1,r+1):P=add(mul(A,P),sc((-1)**j*e[j],eye(n)))
        P=sc(1/((-1)**r*e[r]),P); assert zero(mul(A,P))
        final+=greedy(P,n-r); counts['kernel_vectors']+=n-r
    assert len(final)==n
    Ahat=sc(0,eye(n))
    for i,v in enumerate(final):
        assert all(not dot(v,w)for w in final[:i]); counts['raw_orthogonality']+=i
        g=norm2(v); av=rr(dot(v,mul(A,v)))/(g*g)
        assert av>=0
        Ahat=add(Ahat,sc(av,mul(v,star(v))))
    assert psd(sub(Ahat,sc(1-eps,A)))
    assert psd(sub(sc(1+eps,A),Ahat)); counts['final_loewner']+=2*n*n
    ht(Ahat,*final)
# Deliberately nonzero real and complex pivots, with unequal physical
# column norms and multiple rotations, independent of which full filters
# happen to produce a near-diagonal final block.
for cf in (0,1):
    A=[[z(2),K(QQ(1,5),QQ(1,7) if cf else QQ.zero),z(QQ(-1,6))],
       [K(QQ(1,5),QQ(-1,7) if cf else QQ.zero),z(1),K(QQ(1,8),QQ(1,9) if cf else QQ.zero)],
       [z(QQ(-1,6)),K(QQ(1,8),QQ(-1,9) if cf else QQ.zero),z(QQ(3,2))]]
    assert psd(sub(A,sc(QQ(1,2),eye(3)))) and psd(sub(sc(4,eye(3)),A))
    W=dg([QQ.one,QQ(3,2),QQ(2)])
    vs=[col(W,i)for i in range(3)]
    before=counts['actual_complex_rotations' if cf else 'actual_real_rotations']
    final=local_finish(A,vs,QQ.one,QQ(1,100))
    assert counts['actual_complex_rotations' if cf else 'actual_real_rotations']>before
    Ahat=sc(0,eye(3))
    for v in final:
        g=norm2(v); av=rr(dot(v,mul(A,v)))/(g*g)
        Ahat=add(Ahat,sc(av,mul(v,star(v))))
    assert psd(sub(Ahat,sc(QQ(99,100),A))) and psd(sub(sc(QQ(101,100),A),Ahat))
    counts['final_loewner']+=18
print(json.dumps({'status':'PASS','full_cases':len(full_cases),'profiles':len(profiles)*2,'counts':counts,'height':height},indent=2,sort_keys=True))
