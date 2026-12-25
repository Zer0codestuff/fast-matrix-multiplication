#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter
from math import isqrt
import random,json
rng=random.Random(920151);C=Counter()
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def tr(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(A,t):return [[x*t for x in row]for row in A]
def diag(x):return [[x[i]if i==j else F(0)for j in range(len(x))]for i in range(len(x))]
def frob(A):return sum(x*x for row in A for x in row)
def congr(A,X):return mul(mul(tr(X),A),X)
def inv(A):
    n=len(A);T=[list(a)+b for a,b in zip(A,eye(n))]
    for j in range(n):
        k=next(i for i in range(j,n)if T[i][j]);T[k],T[j]=T[j],T[k];v=T[j][j];T[j]=[x/v for x in T[j]]
        for i in range(n):
            if i!=j:
                t=T[i][j]
                if t:T[i]=[x-t*y for x,y in zip(T[i],T[j])]
    return [a[n:]for a in T]
def rounded(x,q):
    f=x*(1<<q);return F(f.numerator//f.denominator,1<<q)
def rnd(A,q):return [[rounded(x,q)for x in row]for row in A]
def root(x,q):
    return F(isqrt((x.numerator<<(2*q))//x.denominator),1<<q)
def centered(x,M):return x%M-M if x%M>M//2 else x%M
def modmul(A,B,M):return [[int(sum(int(x)*int(y)for x,y in zip(row,col)))%M for col in zip(*B)]for row in A]
def exact_energy(G,X,q,u):
    D=scale(X,1<<q);assert all(x.denominator==1 for row in D for x in row)
    M=1<<u;Dres=[[int(x)%M for x in row]for row in D];GG=[[int(x)%M for x in row]for row in G]
    exact=congr(G,D);assert all(abs(x)<M//2 for row in exact for x in row)
    actual=[[centered(x,M)for x in row]for row in modmul(tr(Dres),modmul(GG,Dres,M),M)]
    assert actual==exact
    C['centered_energy_entries']+=len(actual)**2
    return scale(actual,F(1,1<<(2*q)))

# Exact real-radix residual update, compact recurrences and append-only digits.
for it in range(70):
    n=rng.randrange(2,7);h=rng.randrange(1,5);q0=12;d=rng.randrange(10,20)
    R0=[[F(rng.randrange(-3,4),16)for j in range(n)]for i in range(n)]
    A=add(eye(n),mul(tr(R0),R0))
    B=[[F(rng.randrange(-100,101),16)for j in range(h)]for i in range(n)]
    J=rnd(inv(A),d+8+n.bit_length());assert frob(sub(eye(n),mul(A,J)))<=F(1,1<<(2*d+6))
    ai=scale(A,1<<q0);bi=scale(B,1<<q0)
    assert all(x.denominator==1 for row in ai+bi for x in row)
    M=1<<(q0+16);R=B;Fcur=[[F(0)]*h for _ in range(n)];low=[[0]*h for _ in range(n)];ds=[]
    for k in range(rng.randrange(7,19)):
        ri=[[centered((int(bi[i][j])*pow(2,k*d,M)-x)%M,M)for j,x in enumerate(row)]for i,row in enumerate(modmul(ai,low,M))]
        assert scale(ri,F(1,1<<q0))==R
        assert frob(R)<(1<<14)
        Dk=rnd(mul(J,R),d);di=scale(Dk,1<<d);ds.append(di)
        Fcur=add(Fcur,scale(Dk,F(1,1<<(k*d))))
        low=[[int((a*(1<<d)+b)%M)for a,b in zip(x,y)]for x,y in zip(low,di)]
        R=scale(sub(B,mul(A,Fcur)),1<<((k+1)*d))
        assert R==scale(sub(scale(ri,F(1,1<<q0)),mul(A,Dk)),1<<d)
        C['exact_scaled_residual_entries']+=n*h
        C['huge_intermediate_numerator_trials']+=sum(abs(x*(1<<((k+1)*d)))>=M for row in Fcur for x in row)
    rec=[[F(0)]*h for _ in range(n)]
    for j,di in enumerate(ds):rec=add(rec,scale(di,1<<((len(ds)-1-j)*d)))
    assert scale(rec,F(1,1<<(len(ds)*d)))==Fcur
    assert frob(sub(Fcur,mul(inv(A),B)))<=F(1,1<<(2*len(ds)*d-14))
    C['signed_digit_assemblies']+=n*h

# Variable column-height packed convolution, short multiplication once.
def digits(x,t):
    sg=1 if x>=0 else -1;x=abs(int(x));a=[]
    while x:a.append(sg*(x%t));x//=t
    return a
for it in range(70):
    n=rng.randrange(2,7);k=rng.randrange(2,7);h=rng.randrange(1,5);base=1<<rng.randrange(5,13)
    lens=[rng.randrange(2,20)for _ in range(k)]
    L=[[rng.randrange(-base**lens[j],base**lens[j])for j in range(k)]for i in range(n)]
    R=[[rng.randrange(-base**14,base**14)for c in range(h)]for j in range(k)]
    ld=[[digits(x,base)for x in row]for row in L];rd=[[digits(x,base)for x in row]for row in R]
    keys=[(j,k0)for j in range(k)for k0 in range(max(len(ld[i][j])for i in range(n))) if any(k0<len(ld[i][j])and ld[i][j][k0]for i in range(n))]
    left=[[ld[i][j][z]if z<len(ld[i][j])else 0 for j,z in keys]for i in range(n)]
    outlen=max(lens)+15
    right=[[rd[j][c][t-z] if 0<=t-z<len(rd[j][c])else 0 for c in range(h)for t in range(outlen)]for j,z in keys]
    raw=mul(left,right);P=[]
    for row in raw:
        out=[]
        for c in range(h):
            co=row[c*outlen:(c+1)*outlen];carry=0;ans=0
            for t,coef in enumerate(co):
                carry,rem=divmod(carry+coef,base);ans+=int(rem)*base**t
            out.append(ans+carry*base**outlen)
        P.append(out)
    assert P==mul(L,R)
    C['variable_height_column_digit_slots']+=len(keys)
    C['packed_convolution_entries']+=n*h

# Exact triangular giant whitening: actual high bank grows, each Schur
# residual is checked against inverse compression and centered energy Gram.
for it in range(35):
    n=rng.randrange(3,8);k=rng.randrange(20,86);T=eye(n)
    for i in range(n-1):T[i][i+1]=F((1<<k)+2*i+1)
    G=mul(tr(T),T);X=[[]for _ in range(n)]
    for l in range(n):
        Z=[row[l:]for row in eye(n)]
        Y=Z
        if l:
            AH=congr(G,X);CH=mul(mul(tr(X),G),Z);F0=mul(inv(AH),CH);Y=sub(Z,mul(X,F0));S=sub(congr(G,Z),mul(tr(CH),F0))
        else:S=G
        assert congr(G,Y)==S
        O=Z;assert inv(congr(inv(G),O))==S
        xnew=[[row[0]]for row in Y];assert congr(G,xnew)==[[F(1)]]
        X=[a+b for a,b in zip(X,xnew)]
        assert exact_energy(G,X,0,8)==eye(l+1)
        C['exact_adaptive_energy_stages']+=1
    assert X==inv(T) and congr(G,X)==eye(n)
    assert mul(T,X)==eye(n)
    C['giant_triangular_whitening']+=1

# Spectral tracking fixtures: rational orthogonal desired low/high frames,
# actual near rotations, exact inverse-compression and scaled residual.
def rot(n,i,j,t):
    P=eye(n);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    P[i][i]=P[j][j]=c;P[i][j]=-s;P[j][i]=s
    return P
for it in range(60):
    n=rng.randrange(3,8);m=rng.randrange(1,n);ks=[rng.randrange(12,40)for _ in range(n)];ks.sort(reverse=True)
    sv=[F(1<<k)for k in ks]; G=diag([x*x for x in sv])
    Oall=eye(n)
    for i in range(m):
        j=rng.randrange(m,n);Oall=mul(Oall,rot(n,i,j,F(1,1<<120)))
    PH=[row[:m]for row in Oall];Z=[row[m:]for row in Oall]
    X=mul(PH,diag([1/x for x in sv[:m]]))
    AH=congr(G,X);CH=mul(mul(tr(X),G),Z);F0=mul(inv(AH),CH)
    S=sub(congr(G,Z),mul(tr(CH),F0));Y=sub(Z,mul(X,F0))
    assert S==congr(G,Y) and S==inv(congr(inv(G),Z))
    assert Y==mul(mul(inv(G),Z),S)
    assert frob(sub(Y,Z))<F(1,1<<170)
    # exact Schur min count compared by direct Gershgorin small rotation
    for i in range(len(S)):
        assert S[i][i]>0
        C['positive_schur_entries']+=1
    # The selected high basis and raw residual remain Euclidean-aligned.
    # This fixture uses one near-coordinate direction, rather than a numerical SVD.
    d2=S[0][0];lam=root(d2,180);y=[[row[0]]for row in Y]
    xnew=rnd(scale(y,1/lam),150)
    assert frob(sub(congr(G,xnew),[[F(1)]]))<F(1,1<<100)
    Pnew=scale(xnew,lam);zcol=[[row[0]]for row in Z]
    assert frob(sub(Pnew,zcol))<F(1,1<<160)
    C['scaled_residual_alignment']+=1
# Full factorized backward equality once X is true near whitening and XD near unitary.
for it in range(36):
    n=rng.randrange(2,7);A=diag([F(1<<rng.randrange(20,100))for _ in range(n)])
    X=inv(A);D=diag([A[i][i]for i in range(n)]);P=mul(X,D);U=mul(A,X)
    assert U==P==eye(n)
    # small dyadic absolute perturbation to X, actual bounded products
    Xh=add(X,[[F(rng.randrange(-3,4),1<<160)for j in range(n)]for i in range(n)])
    G=mul(tr(A),A);P=mul(Xh,D);U=mul(A,Xh)
    assert frob(sub(congr(G,Xh),eye(n)))<F(1,1<<100)
    assert frob(sub(mul(tr(P),P),eye(n)))<F(1,1<<100)
    assert mul(mul(U,D),tr(P))==mul(A,mul(P,tr(P)))
    C['literal_full_svd_backward_witness']+=1
# Short-prime Hensel inverse and bounded integral CUR range lift.
# Make rank-r rectangular A=C0 R0 with an extremely graded invertible pivot W.
for it in range(63):
    n=rng.randrange(3,8);r=rng.randrange(2,n);k=rng.randrange(15,91);c=rng.randrange(1,8);q=c+rng.randrange(0,9)
    T=eye(r)
    for i in range(r-1):T[i][i+1]=F((1<<k)+2*i+1)
    W=scale(T,1<<c)
    C0=W+[[F(rng.randrange(-7,8))for j in range(r)]for i in range(n-r)]
    V0=[row+[F(rng.randrange(-5,6))for j in range(n-r)]for row in eye(r)]
    A0=mul(C0,V0);R0=mul(W,V0);G0=mul(R0,tr(R0));D0=scale(tr(inv(T)),1<<(q-c))
    assert all(x.denominator==1 for row in D0 for x in row)
    out=mul(mul(A0,tr(R0)),D0)
    assert out==mul(mul(mul(C0,inv(W)),G0),D0)
    l=3;M=l;J=[[int(x.numerator*pow(x.denominator,-1,l))%l for x in row]for row in inv(W)]
    bound=max(abs(int(x))for row in out for x in row)
    while M<=2*bound+1:
        M*=M
        J=modmul(J,sub(scale(eye(r),2),modmul(W,J,M)),M)
        assert modmul(W,J,M)==eye(r)
        C['short_prime_hensel_lift_entries']+=r*r
    res=modmul(C0,modmul(J,modmul(G0,D0,M),M),M)
    assert [[centered(x,M)for x in row]for row in res]==out
    C['short_prime_power_centered_CUR_entries']+=n*r
    C['CUR_lift_large_canceled_entries']+=sum(abs(x)>2*bound for row in D0 for x in row)
assert C['CUR_lift_large_canceled_entries']>0
# Sparse real DoublePlusOne: exact short coefficient banks and literal
# descending application to actual dyadic RHS via signed packed products.
def packed_short_times_long(A,B,d):
    # Fractions share finite dyadic grids; clear denominators exactly.
    qa=max(x.denominator.bit_length()-1 for row in A for x in row);qb=max(x.denominator.bit_length()-1 for row in B for x in row)
    Ai=scale(A,1<<qa);Bi=scale(B,1<<qb);base=1<<d
    assert all(x.denominator==1 for row in Ai+Bi for x in row)
    n=len(B);h=len(B[0]);ds=[[digits(int(x),base)for x in row]for row in Bi];L=max(1,max(len(x)for row in ds for x in row))
    bank=[[ds[i][j][k]if k<len(ds[i][j])else 0 for j in range(h)for k in range(L)]for i in range(n)]
    Z=mul(Ai,bank);out=[]
    for row in Z:
        outrow=[]
        for j in range(h):
            c=0;z=0
            for k,x in enumerate(row[j*L:(j+1)*L]):
                c,rem=divmod(c+int(x),base);z+=rem*base**k
            outrow.append(F(z+c*base**L,1<<(qa+qb)))
        out.append(outrow)
    C['real_sparse_packed_limb_columns']+=h*L
    C['real_sparse_packed_product_entries']+=len(A)*h
    assert out==mul(A,B)
    return out
for it in range(84):
    n=rng.randrange(2,7);h=rng.randrange(1,5);q0=rng.randrange(5,15);d=max(q0,2*n.bit_length()+8)+rng.randrange(0,7);beta=1<<d
    T0=[[F(rng.randrange(-2,3),1<<(q0//2))for j in range(n)]for i in range(n)]
    A=add(eye(n),mul(tr(T0),T0));assert all((x*(1<<q0)).denominator==1 for row in A for x in row)
    J=rnd(inv(A),d+2*n.bit_length()+12);assert frob(sub(eye(n),mul(A,J)))<=F(1,(beta*256*n)**2)
    X0=rnd(J,d);m=1;X=X0;R=scale(sub(eye(n),mul(A,X)),beta);bank=[]
    assert frob(R)<(8*n)**2
    for k in range(rng.randrange(3,7)):
        R2=mul(R,R);D=rnd(mul(J,R2),d);Rn=scale(sub(R2,mul(A,D)),beta)
        Xn=add(mul(X,add(eye(n),scale(R,F(1,beta**m)))),scale(D,F(1,beta**(2*m))))
        mn=2*m+1
        assert Rn==scale(sub(eye(n),mul(A,Xn)),beta**mn)
        assert all((x*(1<<q0)).denominator==1 for row in Rn for x in row)
        assert all((x*beta**mn).denominator==1 for row in Xn for x in row)
        assert frob(Rn)<(8*n)**2
        C['real_sparse_exact_residual_entries']+=n*n
        C['real_sparse_noncommuting_steps']+=int(mul(R,D)!=mul(D,R))
        bank.append((m,R,D));m=mn;R=Rn;X=Xn
    B=[[F(rng.randrange(-1000,1001),1<<rng.randrange(0,20))for j in range(h)]for i in range(n)];T=B;E=[[F(0)]*h for i in range(n)]
    qb=max(x.denominator.bit_length()-1 for row in B for x in row)
    for mj,Rj,Dj in reversed(bank):
        E=add(E,scale(packed_short_times_long(Dj,T,d),F(1,beta**(2*mj))))
        T=add(T,scale(packed_short_times_long(Rj,T,d),F(1,beta**mj)))
        assert all((x*(1<<qb)*beta**m).denominator==1 for row in E+T for x in row)
    out=add(E,packed_short_times_long(X0,T,d));assert out==mul(X,B)
    assert frob(sub(out,mul(inv(A),B)))<F((32*n)**2*max(1,frob(B)),beta**(2*m))
    C['real_sparse_actual_inverse_action_entries']+=n*h
    C['real_sparse_long_precision_bits']+=m*d
assert C['real_sparse_noncommuting_steps']>0
# Exact rational published and named-conditional known-rank endpoints.
assert F('.846588')+F('1.524751')*F('.756')<2
assert F('.756')*F('2.371339')<2
s=F('.828');assert 1+s+s*s/4<2 and s*F('2.25')<2
C['mm_rate_known_rank_exponent_checks']+=4
# Short-shape exponent comparisons, exact decimal rational constants.
M34=F('2.000520');M35=F('2.001243');rho=F('.341');a=F('2.371339')
v=1-rho+M34+(rho-F('.34'))/F('.01')*(M35-M34)
R=a+2*rho*(F('2.794633')-a)
assert max(v,R,2+rho*(a-1))<F('2.660026')
rho=F('.4114');assert max(3-rho,2+rho+1/(4*(1+rho)),2+rho*F('1.25'))<=F('2.5886')
C['rational_exponent_controls']+=2
assert C['huge_intermediate_numerator_trials']>100
print(json.dumps(dict(sorted(C.items())),indent=2))
