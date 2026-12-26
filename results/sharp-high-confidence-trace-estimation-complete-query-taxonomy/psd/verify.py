#!/usr/bin/env python3
"""Deterministic exact rational algebra controls; not probability or timing measurements."""
from fractions import Fraction as F
from random import Random
import json, math
rng=Random(2612261615)
counts={}
def ck(ok,key):
    assert ok,key
    counts[key]=counts.get(key,0)+1

def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def z(m,n): return [[F(0) for _ in range(n)] for _ in range(m)]
def tr(a): return [list(row) for row in zip(*a)]
def mm(a,b):
    bt=tr(b)
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in bt] for row in a]
def add(a,b): return [[x+y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def mul(s,a): return [[s*x for x in row] for row in a]
def sub(a,b): return add(a,mul(-1,b))
def ip(a,b): return sum((x*y for ar,br in zip(a,b) for x,y in zip(ar,br)),F(0))
def f2(a): return ip(a,a)
def trace(a): return sum(a[i][i] for i in range(len(a)))
def diag(d): return [[F(x) if i==j else F(0) for j in range(len(d))] for i,x in enumerate(d)]
def rmat(m,n): return [[F(rng.randrange(-4,5),rng.randrange(1,5)) for _ in range(n)] for _ in range(m)]
def inv(a):
    n=len(a); aug=[row[:]+e for row,e in zip(a,eye(n))]
    for i in range(n):
        p=next(j for j in range(i,n) if aug[j][i]); aug[i],aug[p]=aug[p],aug[i]
        v=aug[i][i]; aug[i]=[x/v for x in aug[i]]
        for j in range(n):
            if j!=i:
                c=aug[j][i]; aug[j]=[x-c*y for x,y in zip(aug[j],aug[i])]
    return [row[n:] for row in aug]
def pivots(a):
    m=len(a); n=len(a[0]); live=[row[:] for row in a]; p=[]; i=0
    for col in range(n):
        j=next((j for j in range(i,m) if live[j][col]),None)
        if j is None: continue
        live[i],live[j]=live[j],live[i]; c=live[i][col]; live[i]=[x/c for x in live[i]]
        for k in range(i+1,m):
            c=live[k][col]; live[k]=[x-c*y for x,y in zip(live[k],live[i])]
        p.append(col); i+=1
        if i==m: break
    return p
def cols(a,idx): return [[row[i] for i in idx] for row in a]
def psd(a):
    # exact symmetric Schur induction; zero diagonal requires zero row for PSD.
    a=[row[:] for row in a]
    assert a==tr(a)
    while a:
        if any(a[i][i]<0 for i in range(len(a))): return False
        p=next((i for i in range(len(a)) if a[i][i]>0),None)
        if p is None: return all(x==0 for row in a for x in row)
        rest=[i for i in range(len(a)) if i!=p]; den=a[p][p]
        a=[[a[i][j]-a[i][p]*a[p][j]/den for j in rest] for i in rest]
    return True

def nx(A,O):
    Y=mm(A,O); p=pivots(Y)
    if not p: return z(len(A),len(A))
    ob=cols(O,p); yb=cols(Y,p); k=mm(tr(ob),yb)
    return mm(mm(yb,inv(k)),tr(yb))
def orth(n):
    Q=eye(n)
    for _ in range(n+1):
        a,b=rng.sample(range(n),2); h=eye(n)
        c,s=rng.choice([(F(3,5),F(4,5)),(F(5,13),F(-12,13)),(F(0),F(1))]);
        h[a][a]=h[b][b]=c; h[a][b]=-s;h[b][a]=s; Q=mm(Q,h)
    return Q

# Exact exponent and half-integer gamma normalization checks.
def gamma2(k):
    # Gamma(k/2) = factor * sqrt(pi)^parity, k positive integer.
    if k%2==0: return F(math.factorial(k//2-1)),0
    m=(k-1)//2; return F(math.factorial(2*m),4**m*math.factorial(m)),1

def WZ(q,r):
    # Z_{q,r} = rational * sqrt(2)^a * sqrt(pi)^b; qr even for many but general.
    f=F(1); p2=q*r; pp=0
    for j in range(1,r+1):
        for v in (2+j,q-r+j):
            a,b=gamma2(v); f*=a;pp+=b
        a,b=gamma2(3); f/=a;pp-=b
    f*=F(2)**(p2//2); p2%=2
    return f,p2,pp

for r in range(1,38):
    q=4*r
    for k in range(1,r+1):
        E=F(k*(q-r+k),2)
        ck(E==F(q*r-(q+k)*(r-k),2),'wishart_scaling_exponent')
        ck(E==k*F(q-r+1,2)+F(k*(k-1),2),'ordered_small_integral_exponent')
        # arguments encoded by twice their value: exact gamma slope sum.
        first=-sum((F(j+1,2) for j in range(r-k+1,r+1)),F(0))
        second=sum((F(q-r+2*k+j-1,2) for j in range(1,r-k+1)),F(0))-sum((F(q-r+j-1,2) for j in range(1,r+1)),F(0))
        ck(first==-F(k*(2*r-k+3),4),'first_gamma_logq_coefficient')
        ck(second==-F(k*q,2)+k*r-F(3*k*k,4)+F(k,4),'second_gamma_logq_coefficient')
        ck(first+second==-E-F(k,2),'total_gamma_logq_coefficient')
        ck(E>=F(3*q*k,8),'ordered_smallball_exponent_floor')
        num=set(range(2*k+1,r+k+1)); den=set(range(1,r+1)); diff_num=num-den; diff_den=den-num
        ck(len(diff_num)+len(diff_den)+k<=4*k,'canceled_gamma_factor_count')
        if r<=13:
            za,pa,xa=WZ(q+k,r-k); zb,pb,xb=WZ(q,r)
            ratio=za/zb; p2=pa-pb; pp=xa-xb
            # Compare entire gamma ratio using only noncancelled terms and explicit 2^(−E).
            ff=F(1); xp=0
            for j in range(r-k+1,r+1):
                f,y=gamma2(2+j);ff/=f;xp-=y
            for j in diff_num:
                f,y=gamma2(q-r+j);ff*=f;xp+=y
            for j in diff_den:
                f,y=gamma2(q-r+j);ff/=f;xp-=y
            g,y=gamma2(3);ff*=g**k;xp+=k*y
            t2=-2*E; assert t2.denominator==1
            # normalize sqrt2 exponents to parity, using floor on negative exponents
            p2n=int(t2)%2; ff*=F(2)**(int(t2)//2)
            ratio*=F(2)**((p2-p2n)//2)
            ck((p2-p2n)%2==0 and ratio==ff and pp==xp,'literal_gamma_normalization_ratio')

# Ordered-eigenvalue -> bad inverse Schatten4 deterministic threshold transfer.
a0=F(1,32)
for r in range(1,41):
    q=4*r
    for v in (1,2,8,64,256,1024,65536):
        lam=[q*min(a0,F(k,v))*F(rng.randrange(100,111),100) for k in range(1,r+1)]
        # Sorted order may change in equal-cap region; lower thresholds monotonic.
        lam.sort()
        ck(all(x>=q*min(a0,F(k,v)) for k,x in enumerate(lam,1)),'ordered_threshold_condition')
        bad=[x for x in lam if x<a0*q]; Z2=sum((1/x**2 for x in bad),F(0))
        ck(Z2<=2*F(v,q)**2,'bad_schatten4_square_guard')
        ck(all(x>=F(q*k,v) for k,x in enumerate(bad,1)),'bad_only_quantile_bound')

# Actual PSD low rank and full rank Nyström from precommitted banks.
for case in range(90):
    n=rng.randrange(2,7); rank=rng.randrange(1,n+1); C=rmat(n,rank); A=mm(C,tr(C)); O=rmat(n,rng.randrange(1,n+1)); V=rmat(n,3)
    Y=mm(A,O); AV=mm(A,V); At=nx(A,O); B=sub(A,At)
    ck(psd(At) and psd(B),'literal_nystrom_psd_underestimator')
    ck(mm(B,O)==z(n,len(O[0])),'nystrom_sketch_annihilation')
    ck(mm(B,V)==sub(AV,mm(At,V)),'precommitted_residual_action')
    ck(trace(At)+trace(B)==trace(A),'exact_trace_split')
    # Frobenius trace correction using Gram-only available data
    p=pivots(Y)
    if p:
        ob=cols(O,p); yb=cols(Y,p); Ki=inv(mm(tr(ob),yb))
        ck(trace(mm(Ki,mm(tr(yb),yb)))==trace(At),'literal_small_gram_trace')
    for j in range(3):
        v=cols(V,[j]); ck(ip(v,mm(A,v))-ip(v,mm(At,v))==ip(v,mm(B,v)),'literal_corrected_quadratic')
    if len(p)==len(pivots(A)):
        ck(B==z(n,n),'rank_sufficient_exact_recovery')

# Deterministic residual domination (4) and good/bad product split.
for case in range(110):
    n=rng.randrange(3,7); r=rng.randrange(1,n); q=r+2
    l=sorted([F(rng.randrange(1,20),rng.randrange(1,5)) for _ in range(n)],reverse=True)
    A=diag(l); L=diag(l[r:]); O=rmat(n,q); G=O[:r]; V=O[r:]
    if len(pivots(G))!=r: continue
    J=mm(tr(G),inv(mm(G,tr(G)))); ck(mm(G,J)==eye(r),'wide_gaussian_right_pinv_identity')
    M=mm(mm(tr(V),L),V); C=mm(mm(tr(J),M),J); B=sub(A,nx(A,O))
    D=z(n,n)
    for i in range(r):
        for j in range(r): D[i][j]=2*C[i][j]
    for i in range(r,n): D[i][i]=2*l[i]
    ck(psd(sub(D,B)),'deterministic_nystrom_residual_domination')
    T=mm(mm(tr(J),tr(V)),L); R=z(n,n)
    for i in range(r):
      for j in range(r): R[i][j]=C[i][j]
      for j in range(r,n): R[i][j]=R[j][i]=-T[i][j-r]
    for i in range(r,n): R[i][i]=l[i]
    ck(psd(sub(R,B)) and psd(sub(D,R)),'literal_projection_trial_gram')
    Jg=cols(J,list(range(r)))
    for row in Jg:
        for i in range(r//2,r): row[i]=0
    Jb=sub(J,Jg)
    good=mm(mm(tr(Jg),M),Jg); bad=mm(mm(tr(Jb),M),Jb)
    diff=sub(mul(2,add(good,bad)),C)
    ck(diff==mm(mm(tr(sub(Jg,Jb)),M),sub(Jg,Jb)) and psd(diff),'good_bad_psd_cross_dominance')

# Exact Schatten-4 product identity for known singular factors; no numerical eigenvalues.
for case in range(55):
    n=rng.randrange(2,6); Q=orth(n); V=orth(n); W=orth(n)
    s=[F(rng.randrange(0,12),rng.randrange(1,5)) for _ in range(n)]
    e=[F(rng.randrange(0,8),rng.randrange(1,4)) for _ in range(n)]
    J=mm(mm(Q,diag(s)),tr(V)); M=mm(mm(W,diag(e)),tr(W))
    C=mm(mm(tr(J),M),J)
    ck(f2(C)<=max(e)**2*sum(x**4 for x in s),'bad_product_schatten4_holder')

# Gaussian product fourth moment via explicit index contractions.
for case in range(70):
    m=rng.randrange(1,8); q=rng.randrange(1,9); l=[F(rng.randrange(0,8),rng.randrange(1,4)) for _ in range(m)]
    val=F(0)
    for i in range(q):
     for j in range(q):
      for a in range(m):
       for b in range(m):
        # Wick of G_ai G_aj G_bj G_bi, each covariance is same pair indicator.
        x,y,v,w=(a,i),(a,j),(b,j),(b,i)
        val+=l[a]*l[b]*(int(x==y and v==w)+int(x==v and y==w)+int(x==w and y==v))
    ck(val==q*sum(l)**2+q*(q+1)*sum(x*x for x in l),'gaussian_product_fourth_moment')

# Literal two-SPD trace intervals and traceless conditional covariance.
for d in range(8,19):
    p=d//8; m=d-p
    for i in range(m):
     for j in range(m):
      ck((F(2,d) if i==j else F(0))-(F(2*m,d)/m if i==j else 0)==0,'trace_traceless_covariance_zero')
    B=z(d,d)
    for i in range(p): B[i][i]=F(rng.randrange(-3,4))
    for i in range(p):
     for j in range(p,d):B[i][j]=B[j][i]=F(rng.randrange(-2,3),d)
    W=z(d,d)
    for i in range(p,d-1):
        W[i][i]=F(rng.randrange(-3,4),d)
        W[i][i+1]=W[i+1][i]=F(rng.randrange(-2,3),d)
    W[-1][-1]=-trace(W); T0=100*d+trace(B)
    for eps in (F(1,100),F(1,2000),F(1,10**6)):
        h=200*eps*d+F(1,4)
        ck(h>eps*T0,'disjoint_trace_relative_intervals')
        for o in (h,h+1,-h,-h-1):
            delta=diag([0]*p+[o/m]*m)
            A=add(add(mul(100,eye(d)),B),add(W,delta))
            ck(psd(A) and trace(A)==T0+o,'actual_spd_trace_interval')
        ck((1-eps)*(T0+h)>(1+eps)*(T0-h),'relative_trace_separation')

# Adaptive query innovations with exact rare hidden positive spike and both true trace values.
for case in range(66):
    d=rng.randrange(8,13); Q=orth(d); qs=d//4; Qcols=tr(Q)
    # small bounded symmetric noise, so operator norm safely below the analytical norm event
    W=mul(F(1,4*d),add(rmat(d,d),eye(d))); W=add(W,tr(W))
    eps=F(rng.randrange(1,50),100); sigma=min(F(1),1/(264*eps*d)); A0=mul(sigma,add(mul(17,eye(d)),W))
    def run(A):
        live=list(range(d)); order=[]; responses=[]
        for j in range(qs):
            a=0 if not responses else abs(responses[-1][0][0].numerator)%len(live)
            i=live.pop(a); order.append(i); responses.append(mm(A,[[x] for x in Qcols[i]]))
        return order,live,responses
    order,rem,Y=run(A0); Fp=cols(Q,order); P=mm(Fp,tr(Fp)); R=sub(eye(d),P)
    # Exact rational small-angle vector from one exposed and one hidden axis.
    s=sigma/256; a=(1-s*s)/(1+s*s); b=2*s/(1+s*s)
    u=[[a*x+b*y] for x,y in zip(Qcols[rem[0]],Qcols[order[0]])]
    v=mm(P,u); w=mm(R,u); D=sub(mm(u,tr(u)),mm(w,tr(w))); Wp=sub(W,mul(1/sigma,D)); A1=add(mul(sigma,add(mul(17,eye(d)),Wp)),mm(u,tr(u)))
    ck(f2(u)==1 and f2(v)<=sigma**2/256,'literal_small_overlap_guard')
    ck(A1==add(A0,mm(w,tr(w))) and run(A1)==(order,rem,Y),'actual_hidden_spd_coupling_and_transcript')
    ck(psd(A0) and psd(A1),'literal_hidden_pair_psd')
    ck(trace(A1)-trace(A0)==f2(w),'literal_hidden_trace_increment')
    ck((1-eps)*trace(A1)>(1+eps)*trace(A0),'hidden_pair_disjoint_relative_acceptance')
    EX=sub(W,mm(mm(R,W),R))
    logL=F(d,2*sigma)*ip(W,D)-F(d,4*sigma*sigma)*f2(D)
    ck(logL==-F(d,4*sigma*sigma)*(f2(sub(mul(sigma,EX),D))-f2(mul(sigma,EX))),'exposed_gaussian_log_density_exponent')
    ck(ip(W,D)==ip(EX,D),'exposed_block_inner_identity')

# Integer ledgers for the exact analytic exponent (dyadic log proxy within constants).
def lg(x):
    # floor(log2(x)) for positive rational x, only call x>=2
    k=x.numerator.bit_length()-x.denominator.bit_length()
    while F(2)**k>x:k-=1
    return k
for q0 in (4,16,64,256,1024,1<<16,1<<24,1<<40):
 for den in (3,5,16,64,1024,1<<12,1<<24):
    e=F(1,den); L=min(e*e*q0,F(lg(2+e*q0)))
    if L<=1:
        t=F(1,q0)
        ck(L==e*e*q0,'subcritical_exponent_branch') if e*e*q0<=1 else ck(L==1,'dyadic_proxy_endpoint')
    else:
        t=e/L
        ck(q0*t>=1/e,'supercritical_t_range')
        ck(1/(1/(e*e*q0)+1/(L*L))>=L/2,'quadratic_exponent_guard')
        ck(e/t==L,'linear_exponent_guard')
        ck(lg(2+q0*t)*3>=lg(2+e*q0),'nyström_tail_log_guard')
 for ell in (3,8,64,1024,1<<18,1<<32):
  for den in (3,10,1<<8,1<<14):
    e=F(1,den); a=math.isqrt(ell*den*den)+1; b=(ell+lg(2+e*ell)-1)//lg(2+e*ell); q=4*(a+b)
    ck(e*e*q*q>=ell and q*lg(2+e*q)>=ell,'width_inverts_both_exponents')

print(json.dumps({'exact_controls':counts,'total_exact_controls':sum(counts.values()),'seed':2612261615,
'scope':'Exact rational matrix identities and integer half-gamma/parameter ledgers; no probability simulation or hardware.'},sort_keys=True,indent=2))
