#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter,defaultdict
from math import lcm
import random,json
rng=random.Random(921725);N=Counter()
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def tr(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(A,t):return [[x*t for x in row]for row in A]
def diag(x):return [[x[i]if i==j else F(0)for j in range(len(x))]for i in range(len(x))]
def congr(A,X):return mul(mul(tr(X),A),X)
def frob(A):return sum(x*x for row in A for x in row)
def power2(k):return F(1<<k) if k>=0 else F(1,1<<(-k))
def floorlog(x):
    assert x>0;k=x.numerator.bit_length()-x.denominator.bit_length()
    return k if x>=power2(k) else k-1
def rel(x,bits=40):
    x=F(x)
    if not x:return F(0)
    u=power2(floorlog(abs(x))-bits+1);v=abs(x)/u;return (1 if x>0 else -1)*(v.numerator//v.denominator)*u
def rnd(x,q):
    a=x*(1<<q);return F(a.numerator//a.denominator,1<<q)
def rot(n,i,j,t):
    R=eye(n);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t);R[i][i]=R[j][j]=c;R[i][j]=-s;R[j][i]=s;return R
def orth(n):
    Q=eye(n)
    for _ in range(2*n):
        i,j=rng.sample(range(n),2);Q=mul(Q,rot(n,i,j,rng.choice([F(1,2),F(1,3),F(-2,3),F(1,4)])))
    assert mul(tr(Q),Q)==eye(n);return Q
def pd(A):
    A=[list(map(F,row))for row in A]
    for i in range(len(A)):
        d=A[i][i]
        if d<=0:return False
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):A[j][k]-=A[j][i]*A[i][k]/d
    return True
def compare(Y,Q,w,eps):
    T=congr(Y,Q);D=diag(w);assert pd(sub(T,scale(D,1-eps))) and pd(sub(scale(D,1+eps),T))
    assert mul(mul(Q,T),tr(Q))==Y
    N['relative_endpoint_or_function_forms']+=1
    N['exact_LDL_pivots']+=2*len(w)
def action(H,w,Q,truth):
    h=len(H);x=[[F(rng.randrange(-17,18),1<<rng.randrange(0,19))]for i in range(h)]
    q=mul(tr(H),x);c=[[rel(w[i]*rel(row[0],45),45)]for i,row in enumerate(q)]
    y=mul(H,c);z=mul(tr(Q),x);truth_y=mul(Q,[[a*v[0]]for a,v in zip(truth,z)])
    err=mul(tr(Q),sub(y,truth_y));assert mul(Q,err)==sub(y,truth_y)
    energy=sum(row[0]**2/a for row,a in zip(err,truth));norm=sum(a*row[0]**2 for row,a in zip(z,truth));assert energy<=F(1,1<<28)*norm
    N['represented_energy_action_entries']+=h

for it in range(50):
    m=rng.randrange(3,7);n=rng.randrange(3,7);r=rng.randrange(1,min(m,n)+1)
    P0=[row[:r]for row in orth(m)];Q0=[row[:r]for row in orth(n)];den=lcm(*(x.denominator for row in P0+Q0 for x in row))
    s=[F(den**2*(1<<rng.randrange(0,110)))for i in range(r)]
    A=mul(mul(P0,diag(s)),tr(Q0));assert all(x.denominator==1 for row in A for x in row)
    t=F(den)*rel(F(1,den),65);Q=scale(Q0,t);assert all(x.denominator&(x.denominator-1)==0 for row in Q for x in row)
    B=mul(A,Q);sig=[a*t for a in s];q0=max(x.numerator.bit_length() for x in sig)+70
    X=[[rnd(F(1,sig[i]) if i==j else F(0),q0)+F(rng.randrange(-3,4),1<<q0)for j in range(r)]for i in range(r)]
    d=[rel(a*(1+F(rng.randrange(-3,4),1<<50)),60)for a in sig];D=diag(d)
    U=mul(B,X);Z=mul(Q,X);V=mul(X,D)
    assert frob(sub(mul(tr(U),U),eye(r)))<F(1,1<<90)
    assert frob(sub(mul(tr(V),V),eye(r)))<F(1,1<<90)
    eps=F(1,1<<35)
    compare(mul(U,tr(U)),P0,[F(1)]*r,eps)
    compare(mul(mul(U,diag([x*x for x in d])),tr(U)),P0,[x*x for x in s],eps)
    compare(mul(mul(Z,diag([x*x for x in d])),tr(Z)),Q0,[F(1)]*r,eps)
    compare(mul(Z,tr(Z)),Q0,[F(1,x*x) for x in s],eps)
    mu=power2(rng.randrange(-70,150))
    mf=[lambda x:x*x,lambda x:x,lambda x:x*x/(x*x+mu),lambda x:x*x+mu,lambda x:F(1)]
    af=[lambda x:F(1,x*x),lambda x:F(1,x),lambda x:F(1,x*x+mu),lambda x:1+F(1,x*x)]
    for f in mf:
        w=[rel(f(a),55)for a in d];truth=[f(a)for a in s];Y=mul(mul(U,diag(w)),tr(U));compare(Y,P0,truth,eps);action(U,w,P0,truth)
    for f in af:
        w=[rel(a*a*f(a),55)for a in d];truth=[f(a)for a in s];Y=mul(mul(Z,diag(w)),tr(Z));compare(Y,Q0,truth,eps);action(Z,w,Q0,truth)
    N['actual_rank_range_charts']+=1

# Exact sparse signed carry runs; input (signed integer mantissa,binary exponent).
def signed_runs(terms,d):
    beta=1<<d;bins=defaultdict(int)
    for x,e in terms:
        j,r=divmod(e,d);u=abs(x)<<r;sg=1 if x>=0 else -1
        while u:
            u,a=divmod(u,beta);bins[j]+=sg*a;j+=1;N['sparse_raw_digit_records']+=1
    items=sorted((j,x)for j,x in bins.items()if x);runs=[]
    if not items:return 0,[]
    carry=0;last=items[0][0]-1
    def append(a,b,v):
        if v and a<=b:runs.append((a,b,v))
    for j,x in items:
        k=last+1
        while k<j and carry not in (0,-1):
            carry,rem=divmod(carry,beta);append(k,k,rem);k+=1
        if k<j:append(k,j-1,beta-1 if carry==-1 else 0)
        carry,rem=divmod(carry+x,beta);append(j,j,rem);last=j
    if carry<0:return -1,[]
    j=last+1
    while carry:
        carry,rem=divmod(carry,beta);append(j,j,rem);j+=1
    return (1 if runs else 0),runs

def compact(terms,p,d=9):
    sg,runs=signed_runs(terms,d)
    if not sg:return 0,0
    if sg<0:
        sg2,runs=signed_runs([(-x,e)for x,e in terms],d);assert sg2==1
    top=runs[-1][1];span=(p+d-1)//d+2;val=0;k=len(runs)-1
    for e in range(top,top-span,-1):
        while k>=0 and e<runs[k][0]:k-=1
        digit=runs[k][2] if k>=0 and runs[k][0]<=e<=runs[k][1] else 0
        val=(val<<d)+digit
    shift=val.bit_length()-p;val=val>>shift if shift>=0 else val<<(-shift)
    return sg*val,(top-span+1)*d+shift
for it in range(800):
    terms=[(rng.randrange(-(1<<47),1<<47),rng.randrange(-300,300))for i in range(rng.randrange(1,35))]
    if it%4==0:
        terms+= [(-x,e) for x,e in terms[:len(terms)//2]]
    p=rng.randrange(6,80);d=rng.randrange(4,20);u,e=compact(terms,p,d);actual=sum(F(x)*power2(e)for x,e in terms);out=F(u)*power2(e)
    if not actual:assert out==0
    else:assert abs(out-actual)<abs(actual)*power2(1-p)
    N['compact_exact_reference_dots']+=1
for it in range(60):
    E=(1<<rng.randrange(55,140))+rng.randrange(1,100);p=rng.randrange(5,90);d=rng.randrange(4,16)
    u,e=compact([(1,E),(-1,E),(3,-E)],p,d);assert u>0 and F(u)*power2(e+E)==3
    for sg in (-1,1):
        u,e=compact([(sg,E),(-sg,-E)],p,d);assert u==sg*((1<<p)-1) and e==E-p
    assert compact([(17,E),(-16,E),(-1,E),(0,-E)],p,d)==(0,0)
    N['huge_binary_exponent_gap_controls']+=4
print(json.dumps(dict(sorted(N.items())),indent=2))
