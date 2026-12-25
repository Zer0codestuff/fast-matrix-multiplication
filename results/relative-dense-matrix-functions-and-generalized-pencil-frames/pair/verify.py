#!/usr/bin/env python3
from fractions import Fraction as F
from math import isqrt, lcm
from itertools import combinations
import json
import random

rng=random.Random(702526)
def mat(n,m,fn): return [[F(fn(i,j)) for j in range(m)] for i in range(n)]
def eye(n): return mat(n,n,lambda i,j: i==j)
def tr(a): return list(map(list,zip(*a)))
def mm(a,b):
    bt=tr(b)
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in bt] for row in a]
def add(a,b): return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def sub(a,b): return [[x-y for x,y in zip(u,v)] for u,v in zip(a,b)]
def mul(a,x): return [[v*x for v in u] for u in a]
def diag(d): return mat(len(d),len(d),lambda i,j:d[i] if i==j else 0)
def f2(a): return sum((x*x for row in a for x in row),F(0))
def normguard(a,bound): assert f2(a)<=F(bound)**2
def col(a,js): return [[row[j] for j in js] for row in a]
def block(a,ii,jj): return [[a[i][j] for j in jj] for i in ii]
def cat(bs): return [[x for b in bs for x in b[i]] for i in range(len(bs[0]))]
def rq(x,q):
    y=x*(1<<q)
    return F((2*y.numerator+y.denominator)//(2*y.denominator),1<<q)
def rm(a,q): return [[rq(x,q) for x in row] for row in a]
def sqfloor(x,q):
    assert x>=0
    return F(isqrt((x.numerator<<(2*q))//x.denominator),1<<q)
def dot(a,b): return sum((x*y for x,y in zip(a,b)),F(0))
def rot(n,i,j,c=F(3,5),s=F(4,5)):
    assert c*c+s*s==1
    a=eye(n);a[i][i]=a[j][j]=c;a[i][j]=-s;a[j][i]=s
    return a
def inv(a):
    n=len(a)
    w=[row[:] + eye(n)[i] for i,row in enumerate(a)]
    for j in range(n):
        k=next((k for k in range(j,n) if w[k][j]),None)
        if k is None: raise ValueError("singular")
        w[j],w[k]=w[k],w[j]; z=w[j][j];w[j]=[x/z for x in w[j]]
        for k in range(n):
            if k!=j:
                z=w[k][j];w[k]=[x-z*y for x,y in zip(w[k],w[j])]
    return [row[n:] for row in w]


# These finite rational controls exercise the literal identities; they do not
# implement the asymptotic adaptive SVD/whitening primitive.
counts=dict(fixtures=0,common_kernel_cases=0,exact_endpoint_columns=0,
            positive_mode_banks=0,centered_entries=0,long_integer_parts=0,
            simultaneous_relative_forms=0,positive_combinations=0,
            compatible_inverse_checks=0,harmonic_mean_checks=0,
            literal_left_multiplicative_witnesses=0,left_frame_columns=0,
            tiny_modes=0,exact_two_term_complements=0)
EPS=F(1,1<<12)
eta=F(1,1<<22)

def gram(x): return mm(tr(x),x)
def cong(a,x): return mm(mm(tr(x),a),x)
def psdstrict(a):
    assert a==tr(a)
    w=[row[:] for row in a]
    for k in range(len(w)):
        d=w[k][k]; assert d>0
        for i in range(k+1,len(w)):
            for j in range(k+1,len(w)):
                w[i][j]-=w[i][k]*w[k][j]/d

def rel(a,d,e=EPS):
    ix=[i for i,z in enumerate(d) if z]
    for i,z in enumerate(d):
        assert z>=0
        if not z:
            assert all(x==0 for x in a[i])
            assert all(row[i]==0 for row in a)
    if ix:
        b=block(a,ix,ix);D=diag([d[i] for i in ix])
        psdstrict(sub(b,mul(D,1-e)));psdstrict(sub(mul(D,1+e),b))

def capgrid(a):
    ds=[v.denominator for row in a for v in row]
    q=max(x.bit_length()-1 for x in ds)
    assert all(x&(x-1)==0 for x in ds)
    return q

def cent(a,x):
    q=capgrid(a);p=capgrid(x)
    aa=[[int(v*(1<<q)) for v in row] for row in a]
    xx=[[int(v*(1<<p)) for v in row] for row in x]
    m=1<<(q+p+4);den=1<<(q+p)
    y=mm(a,x);assert all(abs(v)<=2 for row in y for v in row)
    yy=mat(len(a),len(x[0]),lambda i,j:F((sum(aa[i][k]*(xx[k][j]%m) for k in range(len(x)))+m//2)%m-m//2,den))
    assert yy==y
    # Reduction in x at its own grid, before multiplying a's numerator,
    # also works with this smaller modulus because final entries are bounded
    # and a's denominator includes q fractional bits.
    assert mat(len(a),len(x[0]),lambda i,j:F((sum(aa[i][k]*(xx[k][j]%(1<<(q+p+3))) for k in range(len(x)))+(1<<(q+p+2)))%(1<<(q+p+3))-(1<<(q+p+2)),den))==y
    counts['centered_entries']+=len(a)*len(x[0])
    counts['long_integer_parts']+=sum(abs(z)>m for row in xx for z in row)
    return y

def bank(c,rbase,udes,mags,ref,q):
    # rbase is an exact dyadic basis for the feature's right range.
    cr=mm(c,rbase)
    w=mm(inv(gram(cr)),mm(tr(cr),udes))
    x=mm(rbase,rm(w,q))
    u=cent(c,x)
    ds=[rq(z,q) for z in mags];assert min(ds)>0
    v=mm(x,diag(ds))
    assert mm(c,v)==mm(u,diag(ds))
    normguard(sub(gram(u),eye(len(ds))),EPS/100)
    normguard(sub(gram(v),eye(len(ds))),EPS/100)
    normguard(sub(v,ref),EPS/100)
    counts['positive_mode_banks']+=1
    return u,v,ds

def zeros(v,ref,c):
    if not ref[0]: return [[] for _ in v]
    p=sub(eye(len(v)),mm(mm(v,inv(gram(v))),tr(v)))
    z=mm(p,rm(ref,90))
    assert all(a==0 for row in mm(c,z) for a in row)
    normguard(sub(gram(z),eye(len(ref[0]))),EPS/100)
    counts['exact_endpoint_columns']+=len(ref[0])
    return z

def pert(mags):
    return mat(len(mags),len(mags),lambda j,i:1 if j==i else eta*min(F(1),mags[j]/mags[i])*(1 if ((j+i)%2==0) else -1))

def getbank(c,alpha,q0,isfeature,q):
    pos=[i for i,a in enumerate(alpha) if a];zero=[i for i,a in enumerate(alpha) if a==0]
    mag=[alpha[i] if isfeature else alpha[i]**2 for i in pos]
    ref=col(q0,pos)
    # Positive rows of actual F/E are a literal exact range basis in
    # both the feature and squared-form experiments.
    rbase=tr(c[1])
    c=c[0]
    if isfeature:
        ud=mat(len(c),len(pos),lambda j,i:pert(mag)[pos.index(j)][i] if j in pos else 0)
    else:
        ud=mm(ref,pert(mag))
    u,v,d=bank(c,rbase,ud,mag,ref,q)
    z=zeros(v,col(q0,zero),c)
    cols={idx:col(v,[i]) for i,idx in enumerate(pos)}
    cols.update({idx:col(z,[i]) for i,idx in enumerate(zero)})
    dd={idx:d[i] for i,idx in enumerate(pos)}
    dd.update({idx:F(0) for idx in zero})
    return u,v,d,cols,dd,pos

def left_witness(f,y,theta,roots,side,small_indices,bankdata):
    pos=[i for i,a in enumerate(theta) if a]
    fy=mm(f,y);rr=[roots[i] for i in pos]
    low=[i for i in pos if i in small_indices]
    u0=mm(col(fy,pos),diag([1/z for z in rr]))
    u,v,d,cols,dd,ix=bankdata
    for i in low:
        assert col(u0,[pos.index(i)])==mul(col(u,[ix.index(i)]),dd[i]/roots[i])
    uhat=rm(u0,80)
    normguard(sub(gram(uhat),eye(len(pos))),EPS)
    ee=mm(mm(sub(uhat,u0),inv(gram(u0))),tr(u0))
    normguard(ee,EPS)
    assert mm(add(eye(len(f)),ee),col(fy,pos))==mm(uhat,diag(rr))
    assert all(not row[i] for row in fy for i in range(len(theta)) if not theta[i])
    counts['literal_left_multiplicative_witnesses']+=1
    counts['left_frame_columns']+=len(pos)


for k in range(10):
    M=2**(80+13*k)
    a0=[[F(1),F(M)],[F(0),F(1)]]
    x0=[[F(1),F(-M)],[F(0),F(1)]]
    assert cent(a0,x0)==eye(2)

for trial in range(8):
    r=4 if trial!=7 else 5
    n=r+int(trial%3!=0)
    qp=eye(n);q0=eye(r)
    for _ in range(r+2):
        i,j=rng.sample(range(n),2);qp=mm(qp,rot(n,i,j))
        i,j=rng.sample(range(r),2);q0=mm(q0,rot(r,i,j))
    active=col(qp,list(range(r)))
    aa=[];bb=[]
    for i in range(r):
        if i==0 and trial%2==0: a,b=F(0),F(1)
        elif i==r-1 and trial%3==0: a,b=F(1),F(0)
        else:
            t=F(1,1<<(14+3*trial+5*i))
            a,b=2*t/(1+t*t),(1-t*t)/(1+t*t)
            if i>=r//2: a,b=b,a
        assert a*a+b*b==1
        aa.append(a);bb.append(b)
        if min(a,b)>0: counts['tiny_modes']+=1
    den=lcm(*(x.denominator for row in active for x in row))*lcm(*(x.denominator for row in q0 for x in row))*lcm(*(x.denominator for x in aa+bb))
    scales=[F(den*(1<<(j*(10+trial)))) for j in range(r)]
    h=mm(diag(scales),tr(active))
    ff=mm(mm(diag(aa),tr(q0)),h);ee=mm(mm(diag(bb),tr(q0)),h)
    # Explicit rectangular rows, including non-axis-aligned common kernel.
    ff=ff+mat(1,n,lambda i,j:0);ee=ee+mat(2,n,lambda i,j:0)
    assert all(v.denominator==1 for row in ff+ee for v in row)
    a=gram(ff);b=gram(ee);g=add(a,b)
    assert g==gram(h)
    q=2*max(int(z).bit_length() for z in scales)+4*(14+3*trial+5*r)+100
    qbank=4*(14+3*trial+5*r)+120
    x=mm(tr(h),diag([rq(1/(z*z),q) for z in scales]))
    fbar=cent(ff,x);ebar=cent(ee,x)
    ac=gram(fbar);bc=gram(ebar)
    normguard(sub(add(ac,bc),eye(r)),EPS/1000)
    lo=[i for i,z in enumerate(aa) if z*z<F(1,2)];hi=[i for i in range(r) if i not in lo]
    assert lo and hi
    true_harm=cong(mm(mm(q0,diag([2*u*u*v*v for u,v in zip(aa,bb)])),tr(q0)),h)
    for feat in [False,True]:
        fb=getbank((fbar if feat else ac,[fbar[i] for i,z in enumerate(aa) if z]),aa,q0,feat,qbank)
        eb=getbank((ebar if feat else bc,[ebar[i] for i,z in enumerate(bb) if z]),bb,q0,feat,qbank)
        u,v,d,acols,ad,ap=fb;u2,v2,d2,bcols,bd,bp=eb
        vv=cat([acols[i] if i in lo else bcols[i] for i in range(r)])
        th=[(ad[i]**(2 if feat else 1)) if i in lo else 1-bd[i]**(2 if feat else 1) for i in range(r)]
        ph=[1-z for z in th]
        for i in range(r):
            assert th[i]+ph[i]==1
            if aa[i]==0 or bb[i]==0: assert th[i]==aa[i]**2
            else:
                assert abs(th[i]-aa[i]**2)<=EPS*aa[i]**2
                assert abs(ph[i]-bb[i]**2)<=EPS*bb[i]**2
                counts['exact_two_term_complements']+=1
        y=mm(x,vv)
        rel(cong(a,y),th);rel(cong(b,y),ph)
        counts['simultaneous_relative_forms']+=2
        normguard(sub(mm(h,y),q0),EPS)
        if n>r:
            assert mm(tr(col(qp,list(range(r,n)))),y)==mat(n-r,r,lambda i,j:0)
            counts['common_kernel_cases']+=1
        for c0,d0 in [(F(1),F(1)),(F(1<<200),F(1,1<<160)),(F(1,1<<180),F(1<<190))]:
            comb=add(mul(a,c0),mul(b,d0))
            weights=[c0*t+d0*u for t,u in zip(th,ph)]
            cc=cong(comb,y)
            rel(cc,weights)
            rel(inv(cc),[1/z for z in weights])
            counts['positive_combinations']+=1;counts['compatible_inverse_checks']+=1
        rel(cong(true_harm,y),[2*t*u for t,u in zip(th,ph)])
        counts['harmonic_mean_checks']+=1
        if feat:
            # Small roots are the literal retained compact values; the
            # complementary large roots are independently rounded.
            ar=[ad[i] if i in lo else sqfloor(th[i],90) for i in range(r)]
            br=[bd[i] if i in hi else sqfloor(ph[i],90) for i in range(r)]
            left_witness(ff,y,th,ar,'F',lo,fb)
            left_witness(ee,y,ph,br,'E',hi,eb)
        counts['fixtures']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
