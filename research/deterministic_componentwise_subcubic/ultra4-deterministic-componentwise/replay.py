"""Exact transparent oracle replay of deterministic componentwise multiplication.

The oracle here is brute force on small matrices; timings are not evidence
for the asymptotic Alman--Vassilevska Williams subroutine.
"""
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product
import json, random, sys
from pathlib import Path
PTH=Path(__file__).resolve().parent

def mat(rows,cols,f):return [[f(i,k)for k in range(cols)]for i in range(rows)]
def shape(A,B):return len(A),len(B),len(B[0])
def finite(a,b):return a is not None and b is not None
def sums(A,B,i,k):
    return [A[i][j]+B[j][k]for j in range(len(B))if finite(A[i][j],B[j][k])]

def direct_max(A,B):
    m,n,p=shape(A,B)
    return mat(m,p,lambda i,k:max(sums(A,B,i,k),default=None))

def equal_exists(A,B,J):
    m,n,p=shape(A,B)
    return mat(m,p,lambda i,k:J[i][k] is not None and any(x==J[i][k]for x in sums(A,B,i,k)))

def prefix_max(A,B):
    m,n,p=shape(A,B)
    offset=max((abs(x) for G in (A,B) for row in G for x in row if x is not None),default=0)
    bits=(2*offset).bit_length()
    f=lambda G,h:[[(x+offset)>>h if x is not None else None for x in row]for row in G]
    start=equal_exists(f(A,bits),f(B,bits),mat(m,p,lambda i,k:0))
    M=mat(m,p,lambda i,k:0 if start[i][k]else None)
    for h in range(bits-1,-1,-1):
        a,b=f(A,h),f(B,h)
        high=equal_exists(a,b,mat(m,p,lambda i,k:2*M[i][k]+2 if M[i][k]is not None else None))
        mid=equal_exists(a,b,mat(m,p,lambda i,k:2*M[i][k]+1 if M[i][k]is not None else None))
        M=mat(m,p,lambda i,k:2*M[i][k]+2*bool(high[i][k])+bool(mid[i][k]and not high[i][k]) if M[i][k]is not None else None)
        assert M==direct_max(a,b)  # independently check every full prefix
    return mat(m,p,lambda i,k:M[i][k]-2*offset if M[i][k]is not None else None),1+2*bits

def masked_class(A,B,r,s,q):
    m,n,p=shape(A,B)
    a=mat(m,n,lambda i,j:A[i][j] if A[i][j] is not None and A[i][j]%q==r else None)
    b=mat(n,p,lambda j,k:B[j][k] if B[j][k] is not None and B[j][k]%q==s else None)
    return a,b

def residue_histogram(A,B,w):
    m,n,p=shape(A,B);q=w+1
    R=sorted({a%q for row in A for a in row if a is not None})
    S=sorted({b%q for row in B for b in row if b is not None})
    Z=mat(m,p,lambda i,k:[])
    for r,s in product(R,S):
        a,b=masked_class(A,B,r,s,q)
        for i,k in product(range(m),range(p)):
            v=sums(a,b,i,k)
            if v:
                x=max(v);Z[i][k].append((x,v.count(x)))
    def answer(V):
        if not V:return None,[0]*(w+1)
        M=max(x for x,c in V);H=[0]*(w+1)
        for x,c in V:
            if M-x<=w:H[M-x]+=c
        return M,H
    return mat(m,p,lambda i,k:answer(Z[i][k]))

def direct_histogram(A,B,w):
    m,n,p=shape(A,B)
    def answer(i,k):
        v=sums(A,B,i,k)
        if not v:return None,[0]*(w+1)
        M=max(v);C=Counter(v)
        return M,[C[M-d]for d in range(w+1)]
    return mat(m,p,answer)

def weighted_equal_labels(L,R,U,V,cut=4):
    m,n,p=shape(L,R);T=mat(m,p,lambda i,k:0)
    c_light=c_heavy=0
    for j in range(n):
        X=defaultdict(list);Y=defaultdict(list)
        for i in range(m):
            if L[i][j] is not None:X[L[i][j]].append((i,U[i][j]))
        for k in range(p):
            if R[j][k] is not None:Y[R[j][k]].append((k,V[j][k]))
        for key in X.keys()&Y.keys():
            if len(X[key])+len(Y[key])<cut:
                c_light+=1
                for (i,u),(k,v)in product(X[key],Y[key]):T[i][k]+=u*v
            else:
                c_heavy+=1
                # A transparent exact rank-one column/row oracle for the
                # heavy matrix product; performance proof tiles those pairs.
                a=[0]*m;b=[0]*p
                for i,u in X[key]:a[i]=u
                for k,v in Y[key]:b[k]=v
                for i,k in product(range(m),range(p)):T[i][k]+=a[i]*b[k]
    return T,c_light,c_heavy

def weighted_target(A,B,J,U,V,mod=7,piece=3,cap=3):
    """Simulate AW disjoint modular accepted pieces and dense weighted pivots."""
    m,n,p=shape(A,B)
    masks=mat(m,p,lambda i,k:[])
    for i,k in product(range(m),range(p)):
        if J[i][k] is None:continue
        for start in range(0,n,piece):
            block=range(start,min(n,start+piece))
            s=[A[i][j]+B[j][k]for j in block if finite(A[i][j],B[j][k])]
            keep=(max(s,default=None)==J[i][k])if mod is None else any((a-J[i][k])%mod==0 for a in s)
            if keep:masks[i][k].append(block)
    F=set() if mod is None else {(i,j,k)for i,j,k in product(range(m),range(n),range(p)) if
       J[i][k] is not None and finite(A[i][j],B[j][k]) and A[i][j]+B[j][k]!=J[i][k] and
       (A[i][j]+B[j][k]-J[i][k])%mod==0}
    failed=set(); ok=0; sparse=0
    L={}
    T=mat(m,p,lambda i,k:0)
    for i,k in product(range(m),range(p)):
        witnesses=[]
        for block in masks[i][k]:
            new=[j for j in block if finite(A[i][j],B[j][k]) and A[i][j]+B[j][k]==J[i][k]]
            if not new:
                chosen=next((i,j,k)for j in block if (i,j,k)in F)
                assert chosen not in failed
                failed.add(chosen)
            else:
                ok+=1
                witnesses.extend(new[:cap-len(witnesses)])
                if len(witnesses)==cap:break
        assert len(witnesses)==len(set(witnesses))
        if len(witnesses)==cap:L[i,k]=set(witnesses)
        else:
            sparse+=1
            T[i][k]=sum(U[i][j]*V[j][k]for j in witnesses)
    dense=len(L);pivots=0;light=heavy=0
    while L:
        popularity=Counter(j for row in L.values()for j in row)
        pivot=min(popularity,key=lambda j:(-popularity[j],j));pivots+=1
        R=[q for q,w in L.items()if pivot in w]
        A0=mat(m,n,lambda i,j:A[i][j]-A[i][pivot]if finite(A[i][j],A[i][pivot])else None)
        B0=mat(n,p,lambda j,k:B[pivot][k]-B[j][k]if finite(B[pivot][k],B[j][k])else None)
        C,lt,ht=weighted_equal_labels(A0,B0,U,V);light+=lt;heavy+=ht
        for i,k in R:
            assert A[i][pivot]+B[pivot][k]==J[i][k]
            T[i][k]=C[i][k]
            del L[i,k]
    ref=mat(m,p,lambda i,k:sum(U[i][j]*V[j][k]for j in range(n)
        if J[i][k] is not None and finite(A[i][j],B[j][k]) and A[i][j]+B[j][k]==J[i][k]))
    assert T==ref and len(failed)<=len(F) and ok<=m*p*cap
    return T,[len(F),len(failed),ok,dense,sparse,pivots,light,heavy]

def interval_weighted(A,B,M,U,V,w,mod,piece=3,cap=3):
    """Independent interval recovery: one modular triage for all w+1 targets."""
    m,n,p=shape(A,B)
    assert w+1<mod
    H=mat(m,p,lambda i,k:[0]*(w+1))
    dense={};failed=set();fos=0;ok=0;eq_calls=0
    for i,k in product(range(m),range(p)):
        if M[i][k] is None:continue
        D={j:M[i][k]-A[i][j]-B[j][k]for j in range(n)if finite(A[i][j],B[j][k])}
        assert all(d>=0 for d in D.values())
        # Construct the accepted blocks as actual modular label intersections.
        fs={j for j,d in D.items()if d>w and d%mod<=w};fos+=len(fs)
        L=[]
        for start in range(0,n,piece):
            block=range(start,min(n,start+piece))
            # Explicit wrap-around label predicate, not a histogram oracle.
            accept=any(((-B[j][k])-(A[i][j]-M[i][k]))%mod<=w for j in block if j in D)
            if not accept:continue
            R=[j for j in block if j in D and D[j]<=w]
            if not R:
                p0=next(j for j in block if j in fs)
                assert (i,p0,k) not in failed
                failed.add((i,p0,k));continue
            ok+=1
            L.extend(R[:cap-len(L)])
            if len(L)==cap:break
        if len(L)==cap:
            dense[i,k]={j:D[j]for j in L}
        else:
            for j in L:H[i][k][D[j]]+=U[i][j]*V[j][k]
    dense_pairs=len(dense)
    while dense:
        C=Counter(j for row in dense.values()for j in row)
        pivot=min(C,key=lambda j:(-C[j],j))
        assigned=[e for e,D in dense.items()if pivot in D]
        L1=mat(m,n,lambda i,j:A[i][j]-A[i][pivot]if finite(A[i][j],A[i][pivot])else None)
        R1=mat(n,p,lambda j,k:B[pivot][k]-B[j][k]if finite(B[pivot][k],B[j][k])else None)
        requested=defaultdict(list)
        for i,k in assigned:
            d0=dense[i,k][pivot]
            for d in range(w+1):requested[d0-d].append((i,k,d))
        for delta,items in requested.items():
            B1=[[a+delta if a is not None else None for a in row]for row in R1]
            T,_,_=weighted_equal_labels(L1,B1,U,V);eq_calls+=1
            for i,k,d in items:H[i][k][d]=T[i][k]
        for x in assigned:del dense[x]
    D=mat(m,p,lambda i,k:[0]*(w+1))
    for i,j,k in product(range(m),range(n),range(p)):
        if M[i][k] is None or not finite(A[i][j],B[j][k]):continue
        d=M[i][k]-A[i][j]-B[j][k]
        if d<=w:D[i][k][d]+=U[i][j]*V[j][k]
    assert H==D and len(failed)<=fos and ok<=m*p*cap
    return H,[fos,len(failed),dense_pairs,eq_calls]

def prime(n):
    from math import isqrt
    while n%2==0 or any(n%j==0 for j in range(3,isqrt(n)+1,2)):n+=1
    return n

def f2(e):return Fraction(2**e)if e>=0 else Fraction(1,2**(-e))
def significand(z,p):
    a,e=z
    if not a:return 0,None
    b=abs(a).bit_length()
    out=(abs(a)>>(b-p))if b>=p else (abs(a)<<(p-b))
    assert 2**(p-1)<=out<2**p
    return (-out if a<0 else out),e+b-1

def encode_round(a,e,p):
    if not a:return 0,0
    sign=1 if a>0 else -1
    a=abs(a);j=max(0,a.bit_length()-p)
    q,r=divmod(a,2**j)
    z=q+(2*r>2**j or 2*r==2**j and q%2==1)
    return sign*z,e+j

def weighted_product(AL,BL,p):
    m,n,k=shape(AL,BL);P=p+4;W=p+(n-1).bit_length()+3
    L=[[significand(x,P)for x in row]for row in AL]
    R=[[significand(x,P)for x in row]for row in BL]
    A=[[e for a,e in row]for row in L];B=[[e for a,e in row]for row in R]
    U=[[a for a,e in row]for row in L];V=[[a for a,e in row]for row in R]
    M,bits=prefix_max(A,B)
    assert M==direct_max(A,B)
    Z=mat(m,k,lambda i,j:0);audit=[0]*8
    for d in range(W+1):
        J=mat(m,k,lambda i,j:M[i][j]-d if M[i][j]is not None else None)
        H,c=weighted_target(A,B,J,U,V)
        for i,j in product(range(m),range(k)):Z[i][j]=2*Z[i][j]+H[i][j]
        audit=[a+b for a,b in zip(audit,c)]
    H,ic=interval_weighted(A,B,M,U,V,W,prime(2*W+3))
    assert Z==mat(m,k,lambda i,j:sum(a*2**(W-d)for d,a in enumerate(H[i][j])))
    def val(i,j):
        if M[i][j] is None:assert Z[i][j]==0;return 0,0
        return encode_round(Z[i][j],M[i][j]-W-2*(P-1),P)
    return mat(m,k,val),audit,bits,W,ic

def cert_error(AL,BL,C,p):
    m,n,k=shape(AL,BL);worst=Fraction(0);zero=0
    cut=-p-50
    for i,l in product(range(m),range(k)):
        v=[(a[0]*b[0],a[1]+b[1]) for a,b in zip(AL[i],(t[l]for t in BL))if a[0]and b[0]]
        a,e=C[i][l]
        if not v:
            assert not a;zero+=1;continue
        M=max(e+abs(a).bit_length()-1 for a,e in v)
        S=Fraction(0);sumref=Fraction(0);tail=Fraction(0)
        for z,g in v:
            if g+abs(z).bit_length()-1 < M+cut:
                tail+=f2(cut);continue
            u=z*f2(g-M);S+=abs(u);sumref+=u
        if not a:val=0
        elif e+abs(a).bit_length()-1<M+cut:
            val=0;tail+=f2(cut)
        else:
            assert e+abs(a).bit_length()-1<=M+n.bit_length()+1
            val=a*f2(e-M)
        err=(abs(val-sumref)+tail)/S
        assert err<=f2(-p)
        worst=max(worst,err)
    return [worst.numerator,worst.denominator],zero

def positive_digit_recovery(rr):
    cases=0
    for x,y in product(product((None,-4,-1,0,3),repeat=3),repeat=2):
        A=[list(x)];B=[[b]for b in y]
        for w in (0,1,3):
            assert residue_histogram(A,B,w)==direct_histogram(A,B,w)
            cases+=1
    digits=0
    for _ in range(535):
        n=rr.randrange(2,18);w=rr.randrange(1,12)
        top=rr.randrange(-2,3)*10**81+rr.randrange(-100,100)
        spread=[0]+[rr.choice([rr.randrange(0,2*w+2),10**81])for _ in range(n-1)]
        K=(8*n).bit_length();b=2**K
        H=sum(b**(w-d)for d in spread if d<=w)
        head=sum(f2(K*(w-d))for d in spread if w<d<=w+7)
        tail=sum(d>w+7 for d in spread)*f2(-7*K)
        eps=Fraction(1,16*n*b**w)
        for z in ((1-eps)*(H+head),(1+eps)*(H+head+tail)):
            assert (z+Fraction(1,2)).numerator//(z+Fraction(1,2)).denominator==H
        ds=[H//(b**(w-d))%b for d in range(w+1)]
        assert ds==[spread.count(d) for d in range(w+1)]
        # Exponent recovery never expands 2^(K*top).
        assert (K*top + (2*H).bit_length()-1 - K*w)//K==top
        digits+=1
    return cases,digits

def main():
    rr=random.Random(995133);report={}
    report['exhaustive_residue_windows_and_huge_exponent_digit_cases']=list(positive_digit_recovery(rr))
    fchecks=0
    for r in range(152):
        m,n,p=4,10,5
        A=mat(m,n,lambda i,j:rr.choice([None,rr.randrange(-50,51)]))
        B=mat(n,p,lambda j,k:rr.choice([None,rr.randrange(-50,51)]))
        a,c=prefix_max(A,B);assert a==direct_max(A,B)
        R=residue_histogram(A,B,9)
        assert R==direct_histogram(A,B,9)
        T,K=weighted_target(A,B,a,mat(m,n,lambda i,j:1),mat(n,p,lambda j,k:1),mod=None,piece=3,cap=2)
        assert T==mat(m,p,lambda i,k:R[i][k][1][0]) and K[:2]==[0,0]
        fchecks+=c*m*p
    report['independent_prefix_cell_checks']=fchecks
    report['conservative_blocked_optimum_count_cell_checks']=152*4*5
    for mode,P in enumerate((12,53,211,509)):
        H=10**62+929;m,n,p=4,9,5
        X=[(i-2)*H for i in range(m)]
        Y=[(-1)**k*(k+1)*H for k in range(p)]
        F=[(j-3)*H for j in range(n)]
        def v(sign):
            b=P+9
            a=rr.randrange(2**(b-1),2**b) if mode in (0,2,3)else 2**(b-1)+rr.randrange(1<<14)
            return sign*a,b-1
        def a(i,j):
            x,q=v(rr.choice((-1,1)))
            d=rr.choice((-8,-1,0,0,1,2)) if mode<3 else rr.choice((-H,-12,0,2,H))
            return (0,0)if i==0 or (i+j)%11==0 else (x,X[i]+F[j]+d-q)
        def b(j,k):
            x,q=v(rr.choice((-1,1)))
            d=rr.choice((-9,-2,0,0,1,3)) if mode<3 else rr.choice((-H,-9,0,3,H))
            return (0,0)if k==p-1 or (j+k)%13==0 else (x,Y[k]-F[j]+d-q)
        A=mat(m,n,a);B=mat(n,p,b)
        C,counts,bits,W,ic=weighted_product(A,B,P)
        e,z=cert_error(A,B,C,P)
        assert z>=8 and counts[0] and counts[1]
        if mode<3:assert counts[3] and counts[5] and counts[6] and counts[7]
        report[str(P)]={'precision':P,'window':W,'output':C,'worst_error':e,'structural_zeros':z,
                        'modular_false_hits_failed_scans_success_scans_dense_light_pivots_eq_light_eq_heavy':counts,
                        'max_query_calls':bits,'interval_false_failed_dense_eq':ic}
        print(P,'accuracy bits, worst |A||B|-scaled error',float(Fraction(*e)),'exact support zeros',z,'scan stats',counts,flush=True)
    print('Exhaustive residue windows and compressed head-digit cases:',report['exhaustive_residue_windows_and_huge_exponent_digit_cases'])
    print('Independent prefix cell checks:',fchecks)
    # Force rejected true intervals with positive wrapped-residue matches,
    # including a multi-piece dense head, so the trial's failed scans are
    # nontrivial independent of the random fixture exponent pattern.
    A=[[13,12,11,13-17,12-17,11-17],[13,13,12,13-17,12-17,11-17]]
    B=[[0,1]for j in range(6)]
    M=direct_max(A,B)
    U=mat(2,6,lambda i,j:(-1)**j*(2**(150+j)+i))
    V=mat(6,2,lambda j,k:(-1)**k*(2**(120+k)+j))
    _,band=interval_weighted(A,B,M,U,V,2,17,piece=1,cap=4)
    assert band[0] and band[1]
    _,denseband=interval_weighted(A,B,M,U,V,2,17,piece=1,cap=2)
    assert denseband[2]==4 and denseband[3]
    report['adversarial_interval_false_failed_dense_eq']=[band,denseband]
    print('Forced modular interval scans:',band,denseband)
    fn=PTH/'checks.json'
    if '--verify' in sys.argv:
        assert json.loads(fn.read_text())==json.loads(json.dumps(report))
    else:fn.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
