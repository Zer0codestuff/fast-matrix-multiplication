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

def energy_lift(a,x,q):
    n=len(a);h=len(x[0]);mod=1<<(q+4);r=1<<q
    xx=[[int(y*r) for y in row] for row in x]
    assert all(F(xx[i][j],r)==x[i][j] for i in range(len(x)) for j in range(h))
    u=mm(a,x)
    assert all(abs(y)<=2 for row in u for y in row)
    y=mat(n,h,lambda i,j:((sum(int(a[i][k])*(xx[k][j]%mod) for k in range(len(x)))+mod//2)%mod-mod//2)*F(1,r))
    assert y==u
    return u,n*h,sum(abs(v)>=mod for row in xx for v in row)

def orthobasis(p,r,q):
    n=len(p);cols=tr(p);basis=[]
    for _ in range(r):
        best=None; bestval=F(-1)
        for v in cols:
            w=v[:]
            for z in basis:
                a=dot(z,w);w=[x-a*y for x,y in zip(w,z)]
            z=dot(w,w)
            if z>bestval:bestval=z;best=w
        assert bestval>F(1,100)
        de=sqfloor(bestval,q+20);assert de>0
        basis.append([rq(x/de,q) for x in best])
    return tr(basis) if basis else [[] for _ in range(n)]

def signframe(w,q=60):
    n=len(w);s=mul(w,F(1,2))
    for _ in range(18):
        s=rm(mul(sub(mul(s,3),mm(mm(s,s),s)),F(1,2)),q)
    normguard(sub(mm(s,s),eye(n)),F(1,1<<35))
    pp=mul(add(eye(n),s),F(1,2));pn=mul(sub(eye(n),s),F(1,2))
    r=sum((pp[i][i] for i in range(n)),F(0));rank=(2*r.numerator+r.denominator)//(2*r.denominator)
    assert abs(r-rank)<F(1,100)
    z=cat([orthobasis(pp,rank,q),orthobasis(pn,n-rank,q)])
    normguard(sub(mm(tr(z),z),eye(n)),F(1,1<<30))
    return z,rank

counts=dict(rational_fixtures=0,actual_sign_blocks=0,centered_entries=0,huge_canceled_entries=0,
            signed_congruences=0,paired_svd_witnesses=0,rank_compressions=0,
            hensel_inverse_entries=0,rank_centered_entries=0,tiny_irrational_modes=0,
            relative_interval_checks=0,forward_frame_checks=0,recovered_signs=0,
            reference_relative_residuals=0,multisign_cluster_projectors=0)

for k in range(28):
    n=4 if k%2==0 else 6
    q0=eye(n)
    for _ in range(n+2):
        i,j=rng.sample(range(n),2);q0=mm(q0,rot(n,i,j))
    assert mm(tr(q0),q0)==eye(n)
    den=lcm(*(x.denominator for row in q0 for x in row))
    e=1<<22; ds=[]; true=[];rat=[]
    for j in range(n//2):
        scale=2**(j*(45+3*k))
        d=(den*e)**2*scale;ds += [F(d),F(d)]
        a=rng.randrange(1,8);bb=rng.randrange(1,8)
        true.extend([F(den**2*(e+a)**2*scale),-F(den**2*(e+bb)**2*scale)])
        rat += [F(e,e+a),F(e,e+bb)]
    a=mm(mm(q0,diag(true)),tr(q0));assert all(x.denominator==1 for row in a for x in row)
    mix=eye(n)
    for c in range(n//2):mix=mm(mix,rot(n,2*c,2*c+1))
    v0=mm(q0,mix);p0=mm(mm(q0,diag([1 if x>0 else -1 for x in true])),mix)
    # A true tiny cross-cluster perturbation: scale the leakage so both paired banks remain bounded.
    leak=eye(n)
    for jj in range(n):
        ii=(jj+2)%n
        leak[ii][jj]+=F(1,1<<30)*min(F(1),ds[jj]/ds[ii])
    vraw=mm(v0,leak)
    q=2*max(int(x).bit_length() for x in ds)+100
    x=rm(mm(vraw,diag([1/d for d in ds])),q)
    u,c,h=energy_lift(a,x,q);v=mm(x,diag(ds))
    counts['centered_entries']+=c;counts['huge_canceled_entries']+=h
    normguard(sub(mm(tr(u),u),eye(n)),F(1,10000))
    normguard(sub(mm(tr(v),v),eye(n)),F(1,10000))
    normguard(sub(mm(a,v),mm(u,diag(ds))),0)
    # Literal matched SVD witness with common rotation, not separately selected frames.
    bi=mm(mm(tr(mix),diag([1/abs(x) for x in true])),mix)
    fl=mm(mm(mm(u,diag(ds)),bi),tr(p0))
    fr=mm(v,tr(v0))
    assert mm(mm(fl,a),tr(fr))==mm(mm(u,diag(ds)),tr(v))
    normguard(sub(fl,eye(n)),F(1,10000));normguard(sub(fr,eye(n)),F(1,10000))
    counts['paired_svd_witnesses']+=1
    out=[]
    for c in range(n//2):
        idx=[2*c,2*c+1]
        vv=rm(col(v,idx),60);uu=rm(col(u,idx),60)
        w=mm(tr(vv),uu);w=mul(add(w,tr(w)),F(1,2))
        o,r=signframe(w);assert r==1
        z=rm(mm(vv,o),60);out.append(z)
        counts['actual_sign_blocks']+=1;counts['recovered_signs']+=2
    z=cat(out);qref=q0
    # Align singleton signed columns with their true reference orientation.
    qq=tr(qref);zz=tr(z)
    qq=[[x if dot(v,w)>=0 else -x for x in w] for v,w in zip(zz,qq)]
    qref=tr(qq)
    normguard(sub(z,qref),F(1,1000));counts['forward_frame_checks']+=n
    f=mm(mm(z,diag(rat)),tr(qref))
    signed=[d if i%2==0 else -d for i,d in enumerate(ds)]
    assert mm(mm(f,a),tr(f))==mm(mm(z,diag(signed)),tr(z))
    normguard(sub(f,eye(n)),F(1,1000))
    counts['signed_congruences']+=1;counts['rational_fixtures']+=1

# Exact modular/Hensel symmetric range compression when rank is smaller than order.
def modmat(a,m):return [[int(x)%m for x in row] for row in a]
def mmp(a,b,m):return [[int(x)%m for x in row] for row in mm(a,b)]
def invp(a,p):
    n=len(a);w=[list(map(lambda x:int(x)%p,row))+[int(j==i) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        k=next((k for k in range(j,n) if w[k][j]),None)
        if k is None:return None
        w[j],w[k]=w[k],w[j];u=pow(w[j][j],-1,p);w[j]=[(x*u)%p for x in w[j]]
        for k in range(n):
            if k!=j:
                z=w[k][j];w[k]=[(x-z*y)%p for x,y in zip(w[k],w[j])]
    return [row[n:] for row in w]
for k in range(15):
    n=6;r=4;z=eye(n)
    for _ in range(9):i,j=rng.sample(range(n),2);z=mm(z,rot(n,i,j))
    den=lcm(*(x.denominator for row in z for x in row))
    vals=[den**2,-den**2,den**2*(1<<(40+k)),-den**2*(1<<(40+k)),0,0]
    a=mm(mm(z,diag(vals)),tr(z));assert all(x.denominator==1 for row in a for x in row)
    for jj in combinations(range(n),r):
        w=block(a,jj,jj)
        try:wi=inv(w);break
        except ValueError:pass
    else:raise AssertionError
    c=col(a,jj);assert mm(mm(c,wi),tr(c))==a
    q0=col(z,range(r));x=mm(mm(inv(mm(tr(c),c)),tr(c)),q0)
    q=2*max(abs(v).bit_length() for v in vals)+120
    x=rm(x,q); qbank,cnt,hh=energy_lift(c,x,q)
    counts['centered_entries']+=cnt;counts['huge_canceled_entries']+=hh
    normguard(sub(mm(tr(qbank),qbank),eye(r)),F(1,1<<30))
    # Exact range condition and compact symmetric compression.
    assert mm(mm(q0,tr(q0)),qbank)==qbank
    integer=[[int(v*(1<<q)) for v in row] for row in qbank]
    h=mm(tr(c),integer)
    exact=mm(mm(tr(integer),a),integer)
    assert all(x.denominator==1 for row in exact for x in row)
    bound=max(abs(int(x)) for row in exact for x in row)
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101):
        j=invp(w,p)
        if j is not None:break
    else:raise AssertionError
    m=p
    while m<=2*bound:
        m=m*m;j=mmp(j,sub(mul(eye(r),2),mmp(w,j,m)),m)
        assert mmp(w,j,m)==eye(r)
        counts['hensel_inverse_entries']+=r*r
    result=mmp(mmp(tr(h),j,m),h,m)
    result=[[int(x) if 2*x<m else int(x)-m for x in row] for row in result]
    assert result==exact
    counts['rank_compressions']+=1;counts['rank_centered_entries']+=r*r

# Integer SPD and negative copies with truly subunit irrational eigenvalues.
# The reference eigenspaces are obtained from certified rational sqrt intervals of a quadratic;
# the fixture executes only the actual postprocessing, not the adaptive core.
for k in range(18):
    K=1<<(20+4*k);T=K*K+2;q=12*K.bit_length()+160
    zl=sqfloor(F(T*T-4),q+20);zh=zl+F(1,1<<(q+20))
    lo=(T+zl)/2;hi=(T+zh)/2
    assert (2*lo-T)**2<=T*T-4<=(2*hi-T)**2
    large=(lo+hi)/2
    small=1/large
    smalllo=1/hi;smallhi=1/lo
    dl=rq(large,q);ds=rq(small,q)
    assert 0<smallhi<1 and 0<ds
    for d,l,h in ((dl,lo,hi),(ds,smalllo,smallhi)):
        assert F(999999,1000000)*h<d<F(1000001,1000000)*l
        counts['relative_interval_checks']+=2
    bb=[[F(K*K+1),F(K)],[F(K),F(1)]]
    a=mat(4,4,lambda i,j:bb[i][j] if i<2 and j<2 else (-bb[i-2][j-2] if i>=2 and j>=2 else 0))
    denom=sqfloor((large-1)**2+K*K,q+10)
    cx=(large-1)/denom; sx=F(K)/denom
    # reference columns +large,-large,+small,-small
    q0=[[cx,0,-sx,0],[sx,0,cx,0],[0,cx,0,-sx],[0,sx,0,cx]]
    q0=[[F(x) for x in row] for row in q0]
    normguard(sub(mm(tr(q0),q0),eye(4)),F(1,1<<120))
    # A true tiny relative residual of the high-precision reference, not merely an absolute norm test.
    for j,d0 in enumerate([dl,-dl,ds,-ds]):
        normguard(sub(mm(a,col(q0,[j])),mul(col(q0,[j]),d0)),abs(d0)*F(1,1<<40))
        counts['reference_relative_residuals']+=1
    mix=mm(rot(4,0,1),rot(4,2,3))
    vraw=mm(q0,mix);d=[dl,dl,ds,ds]
    x=rm(mm(vraw,diag([1/v for v in d])),q)
    u,c,h=energy_lift(a,x,q);v=mm(x,diag(d))
    counts['centered_entries']+=c;counts['huge_canceled_entries']+=h
    normguard(sub(mm(tr(u),u),eye(4)),F(1,1<<50))
    normguard(sub(mm(tr(v),v),eye(4)),F(1,1<<50))
    out=[]
    for cc in (0,1):
        ids=[2*cc,2*cc+1];vv=rm(col(v,ids),60);uu=rm(col(u,ids),60)
        w=mm(tr(vv),uu);w=mul(add(w,tr(w)),F(1,2));o,r=signframe(w);assert r==1
        out.append(rm(mm(vv,o),60));counts['actual_sign_blocks']+=1;counts['recovered_signs']+=2
    z=cat(out)
    # frame compared against a reference enclosed by the exact quadratic root/sqrt intervals.
    for a0,b0 in zip(tr(z),tr(q0)):
        assert abs(dot(a0,b0))>F(999999999,1000000000)
        counts['forward_frame_checks']+=1
    counts['tiny_irrational_modes']+=2

# Multiple true positive and/or negative directions within a single magnitude cluster.
# Only projectors, not a basis of a repeated sign eigenspace, are identifiable.
for k in range(12):
    n=4 if k%2==0 else 6
    q0=eye(n);mix=eye(n)
    for _ in range(2*n):
        i,j=rng.sample(range(n),2);q0=mm(q0,rot(n,i,j))
        i,j=rng.sample(range(n),2);mix=mm(mix,rot(n,i,j))
    den=lcm(*(x.denominator for row in q0 for x in row));d=F(den**2*(1<<(40+3*k)))
    r=2 if k%3 else n-1
    true=[d]*r+[-d]*(n-r)
    a=mm(mm(q0,diag(true)),tr(q0));assert all(x.denominator==1 for row in a for x in row)
    x=rm(mul(mm(q0,mix),1/d),2*int(d).bit_length()+100)
    q=2*int(d).bit_length()+100
    u,c,h=energy_lift(a,x,q);v=mm(x,diag([d]*n))
    counts['centered_entries']+=c;counts['huge_canceled_entries']+=h
    w=mm(tr(rm(v,60)),rm(u,60));w=mul(add(w,tr(w)),F(1,2))
    o,r_actual=signframe(w);assert r_actual==r
    vh=rm(mm(v,o),60)
    for ii in (list(range(r)),list(range(r,n))):
        proj=mm(col(q0,ii),tr(col(q0,ii)))
        got=mm(col(vh,ii),tr(col(vh,ii)))
        normguard(sub(proj,got),F(1,1<<30))
        counts['multisign_cluster_projectors']+=1
    counts['actual_sign_blocks']+=1;counts['recovered_signs']+=n
print(json.dumps(counts,sort_keys=True,indent=2))
