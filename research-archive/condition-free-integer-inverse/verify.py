"""Exact fixtures for the unconditional random gauge and verified inverse banks.
The short BLS fractional oracle is substituted by elementary exact rational
inversion in these finite fixtures, not an implementation/benchmark of BLS.
"""
from fractions import Fraction as F
from random import Random
from collections import Counter
import math,json
rng=Random(102761)
st=Counter()

def zmat(m,n):return [[F(0)]*n for _ in range(m)]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def tr(A):return [list(c) for c in zip(*A)]
def mm(A,B):return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def add(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(x,y)] for x,y in zip(A,B)]
def sc(A,c):return [[c*x for x in r] for r in A]
def maxabs(A):return max(abs(x) for r in A for x in r)
def norminf(A):return max(sum(abs(x) for x in r) for r in A)
def frobsq(A):return sum(x*x for r in A for x in r)
def prefix(A,t):return [r[:t] for r in A[:t]]
def take(A,i,j):return [[A[a][b] for b in j] for a in i]
def diag(v):return [[x if i==j else F(0) for j in range(len(v))] for i,x in enumerate(v)]
def inv(A):
    n=len(A);B=[r[:]+eye(n)[i] for i,r in enumerate(A)]
    for j in range(n):
        i=next(i for i in range(j,n) if B[i][j]);B[j],B[i]=B[i],B[j]
        v=B[j][j];B[j]=[x/v for x in B[j]]
        for i in range(n):
            if i!=j:
                v=B[i][j]
                if v:B[i]=[x-v*y for x,y in zip(B[i],B[j])]
    assert [r[:n] for r in B]==eye(n)
    return [r[n:] for r in B]
def invmod(A,p,M):
    n=len(A);B=[[int(x)%M for x in r]+[int(i==j) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        i=next((i for i in range(j,n) if B[i][j]%p),None)
        if i is None:return None
        B[j],B[i]=B[i],B[j];v=pow(B[j][j],-1,M);B[j]=[x*v%M for x in B[j]]
        for i in range(n):
            if i!=j:
                v=B[i][j]
                if v:B[i]=[(x-v*y)%M for x,y in zip(B[i],B[j])]
    assert [r[:n] for r in B]==[[int(i==j) for j in range(n)] for i in range(n)]
    return [r[n:] for r in B]

def isint(A):return all(x.denominator==1 for r in A for x in r)
def pow2(e):return F(2**e) if e>=0 else F(1,2**(-e))
def lceil(v):
    assert v>0
    e=v.numerator.bit_length()-v.denominator.bit_length()
    while pow2(e)<v:e+=1
    while pow2(e-1)>=v:e-=1
    return e
def rn(x,p):
    return F(round(x*2**p),2**p)
def grid(A,p):return [[rn(x,p) for x in r] for r in A]
def gm(A,B,p):return grid(mm(A,B),p)

def inv_grid(A,p):
    n=len(A);B=[r[:]+eye(n)[i] for i,r in enumerate(A)]
    for j in range(n):
        i=max(range(j,n),key=lambda i:abs(B[i][j]));assert B[i][j]
        B[j],B[i]=B[i],B[j]
        v=B[j][j];B[j]=[rn(x/v,p) for x in B[j]]
        for i in range(n):
            if i!=j:
                v=B[i][j]
                if v:B[i]=[rn(x-v*y,p) for x,y in zip(B[i],B[j])]
    return [r[n:] for r in B]
def proper(Ki):
    s=math.lcm(*(x.denominator for r in Ki for x in r))
    N=[[int(x*s)%s for x in r] for r in Ki]
    return s,N
def center(x,M):return x-M if x>M//2 else x

def prime_after(p):
    return next(t for t in range(p+1,p+200) if all(t%q for q in range(2,1+math.isqrt(t))))
class Reject(Exception):pass

def checked_columns(M,Mi,idx,H,b,inject=False,short_mod=False):
    """Return exact selected bank or reject, using candidate signed modular lift.
    The exact Mi oracle here only supplies the fractional part (BLS substitute)."""
    t=len(M);k=len(idx);s,remnum=proper(Mi)
    Fnum=[[remnum[i][j] for j in idx] for i in range(t)]
    p=101
    while invmod(M,p,p) is None:p=prime_after(p)
    X=p
    while X<2**b:X*=p
    ell=1
    while X**ell<=4*(2**H+2):ell+=1
    st['max_bank_digit_width']=max(st['max_bank_digit_width'],k*ell)
    modulus=X**ell if not short_mod else p
    mod=invmod(M,p,modulus);si=pow(s,-1,modulus)
    assert mod is not None
    Z=[[center((mod[i][j]-Fnum[i][v]*si)%modulus,modulus) for v,j in enumerate(idx)] for i in range(t)]
    if inject:Z[0][0]+=1
    # Known fraction. Its short product with M is integral; compute by literal dyadic rounding.
    frac=[[F(x,s) for x in r] for r in Fnum]
    frac_grid=grid(frac,2*b+4*t.bit_length()+8)
    T=[[round(x) for x in r] for r in mm(M,frac_grid)]
    assert T==mm(M,frac)             # independent exact fixture check of the small-integer theorem
    st['short_fractional_product_entries']+=t*k
    E=[[F(i==j) for j in idx] for i in range(t)]
    if mm(M,Z)!=sub(E,T):
        st['rejected_bank_certificates']+=1
        raise Reject('actual integer bank verification failed')
    exact=add(Z,frac)
    assert exact==[[Mi[i][j] for j in idx] for i in range(t)]
    st['accepted_bank_entries']+=t*k
    return exact

def integral_chain(n,a,b):
    # Reversed (I+aJ)(I+bJ^T), det=1, very large inverse for long chains.
    T=eye(n);S=eye(n)
    for i in range(n-1):T[i+1][i]=a;S[i][i+1]=b
    p=list(range(n-1,-1,-1));return take(mm(T,S),p,p)
def blockdiag(lst):
    n=sum(len(x) for x in lst);M=zmat(n,n);i=0
    for A in lst:
        for j,r in enumerate(A):M[i+j][i:i+len(r)]=r
        i+=len(A)
    return M

# Finite actual rejection sampler using Python Decimal as small-fixture stand-in
# for bounded Taylor series arithmetic; weights are rounded to a finite q-bit integer.
from decimal import Decimal, localcontext
def rounded_gaussian_integer(n):
    tbits=15+2*n.bit_length();R=4+2*n.bit_length();den=2**tbits;qbits=50+2*n.bit_length()
    out=[]
    with localcontext() as ctx:
        ctx.prec=80
        for i in range(n):
            row=[]
            for j in range(n):
                for attempt in range(2000):
                    x=rng.randint(-R*den,R*den)
                    u=Decimal(x)/Decimal(den)
                    a=int((-(u*u)/2).exp()*Decimal(2**qbits))
                    if rng.randrange(2**qbits)<a:
                        row.append(F(x));break
                else:raise Reject('fixture sampler cap')
            out.append(row)
    return out

def exact_gauge(A,U,V,inject=False,badcap=False,short_mod=False):
    n=len(A);K=mm(mm(tr(U),A),V)
    assert isint(K)
    b=max(1,max(abs(int(x)).bit_length() for r in K for x in r))+n.bit_length()+4
    groups=[];j=1;t0=0
    while t0<n:
        t=n-n//2**j;k=t-t0;rest=n-t+1
        H=math.ceil(2*n*b/rest)      # smaller concrete fixture constant, not the proof's global constant
        assert k*H<=4*n*b
        groups.append((t,H,list(range(t0,t))))
        t0=t;j+=1
    # Exact modular pretest across all prescribed leading prefixes; fixture
    # accepts a prime uniformly known good or explicitly rejects here.
    prime=103
    if any(invmod(prefix(K,t),prime,prime) is None for t,H,idx in groups):
        st['rejected_prefix_pretests']+=1
        raise Reject('singular modular prefix')
    old=zmat(n,n);Yk=zmat(n,n);Ya=zmat(n,n);prev=0;prevH=None
    for t,H,idx in groups:
        k=len(idx);M=prefix(K,t);Mi=inv(M)
        if prevH is not None:
            assert maxabs(sub(prefix(Yk,prev),prefix(old,prev)))<F(1,8)
            if maxabs(prefix(Yk,prev))>2**prevH:raise Reject('previous prefix norm cap')
        C=checked_columns(M,Mi,idx,H,b,inject=inject,short_mod=short_mod)
        R=tr(checked_columns(tr(M),tr(Mi),idx,H,b))
        B=take(Mi,idx,idx);Bi=inv(B)
        assert take(C,idx,range(k))==B and take(R,range(k),idx)==B
        # Prefix and Schur complement bound checks; fixture verifies exact differences.
        if prev:
            assert norminf(Bi)<=norminf(K)+norminf(K)**2*norminf(prefix(old,prev))
        else:assert Bi==M
        W=mm(mm(C,Bi),R)
        assert add(prefix(old,t),W)==Mi
        for i in range(t):
            for j in range(t):old[i][j]=Mi[i][j]
        # Rounded small inverse using elementary pivoted rounded grid operations.
        # This does not implement the theorem's asymptotic SPD inverse.
        precision=12*H+20*n.bit_length()+30
        Cb,Rb,Bb=grid(C,precision),grid(R,precision),grid(B,precision)
        Bib=inv_grid(Bb,precision)
        Wb=gm(gm(Cb,Bib,precision),Rb,precision)
        assert frobsq(sub(Wb,W))<F(1,(64*(n+1))**2)
        Ca=gm([r[:t] for r in V],Cb,precision)
        Ra=gm(Rb,tr([r[:t] for r in U]),precision)
        Ab=gm(gm(Ca,Bib,precision),Ra,precision)
        true_a=mm(mm([r[:t] for r in V],W),tr([r[:t] for r in U]))
        assert frobsq(sub(Ab,true_a))<F(1,(64*(n+1))**2)
        q=(64*(n+1)**2).bit_length()+1
        for i in range(t):
            for j in range(t):Yk[i][j]+=rn(Wb[i][j],q)
        Ya=add(Ya,grid(Ab,q))
        assert maxabs(sub(prefix(Yk,t),Mi))<F(1,8)
        cap=2**H if not badcap else 0
        if maxabs(prefix(Yk,t))>cap:
            st['rejected_norm_caps']+=1
            raise Reject('prefix norm cap')
        prev=t;prevH=H
        st['prefix_groups']+=1
        st['exact_border_coefficients']+=t*t
        st['rounded_group_coefficients']+=t*t+n*n
    Ai=inv(A);assert maxabs(sub(Ya,Ai))<F(1,8)
    s,Fnum=proper(Ai)
    Z=[[round(Ya[i][j]-F(Fnum[i][j],s)) for j in range(n)] for i in range(n)]
    actual=[[F(s*Z[i][j]+Fnum[i][j],s) for j in range(n)] for i in range(n)]
    assert actual==Ai and mm(A,actual)==eye(n)
    st['full_inverse_entries']+=n*n
    st['fixtures']+=1
    st['max_integer_inverse_bits']=max(st['max_integer_inverse_bits'],max(0,lceil(maxabs(Ai))))
    if any(x.denominator>1 for row in Ai for x in row):st['nonunimodular_fraction_fixtures']+=1

def main2():
    cases=[
      integral_chain(2,32,64),
      integral_chain(3,2**12,2**13),
      sc(integral_chain(4,2**10,2**12),7),
      integral_chain(6,2**30,2**40),
      sc(integral_chain(8,2**60,2**61),3),
      integral_chain(12,2**9,2**8),
      blockdiag([integral_chain(4,2**10,2**12),integral_chain(6,2**15,2**16)]),
      sc(blockdiag([integral_chain(3,2**7,2**8),integral_chain(4,2**5,2**9)]),2**150+1),
    ]
    for n in [2,3,4,5,6,7,8]:
        while True:
            A=[[F(rng.randint(-20,20)) for j in range(n)] for i in range(n)]
            if invmod(A,103,103) is not None:break
        cases.append(A)
    for A in cases:
        n=len(A)
        for attempt in range(30):
            U,V=rounded_gaussian_integer(n),rounded_gaussian_integer(n)
            try:exact_gauge(A,U,V);break
            except Reject:continue
        else:raise AssertionError('no successful finite fixture gauge')
    # Explicit malicious aliases are NEVER accepted.
    A=integral_chain(4,32,64);U=V=eye(4)
    for mode in ['injected','cap','short_mod']:
        try:exact_gauge(A,U,V,inject=mode=='injected',badcap=mode=='cap',short_mod=mode=='short_mod')
        except Reject:st['forced_rejection_controls']+=1
        else:raise AssertionError('malicious control accepted')
    # Deliberately bad s_min(A_prefix)/sigma_t ratio, but verified bank and
    # prefix caps still accept: correctness never assumes a good Gaussian gauge.
    A=diag([F(1),F(2**120),F(2**120),F(2**120)])
    exact_gauge(A,eye(4),eye(4))
    st['accepted_deliberately_ungraded_gauge_controls']+=1
    A=eye(4);U=eye(4);V=eye(4);V[0],V[2]=V[2],V[0]
    try:exact_gauge(A,U,V)
    except Reject:st['forced_singular_prefix_controls']+=1
    else:raise AssertionError('singular prefix accepted')
    print(json.dumps(dict(sorted(st.items())),indent=2))
if __name__=='__main__':main2()
