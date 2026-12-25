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


# Independent finite rational fixtures. Known rational graph modes are used
# to construct literal paired banks, not to simulate the adaptive eigensolver.
counts=dict(multichain_blocks=0,mixed_finite_simple_chain=0,common_blocks=0,finite_nonzero=0,finite_zero=0,infinite_simple=0,infinite_two=0,nontrivial_chain_gauges=0,exact_HG_projection_tests=0,exact_full_block_separations=0,exact_frame_inversions=0,actual_signed_kernel_embeddings=0,pencils=0,exact_graph_columns=0,centered_feature_entries=0,
            schur_embeddings=0,exact_low_bank_identities=0,exact_positive_support=0,
            simultaneous_positive_forms=0,signed_relative_forms=0,
            literal_paired_residuals=0,sign_projector_counts=0,
            actual_mixed_sign_rotations=0,zero_modes=0,reciprocal_pairs=0,
            relative_eigenvalues=0,matched_g_frame_checks=0)
EPS=F(1,1<<10)
ETA=F(1,1<<20)
def zero(n,m):return mat(n,m,lambda i,j:0)
def vcat(a,b):return a+b
def two(a,b,c,d):return vcat(cat([a,b]),cat([c,d]))
def gram(a):return mm(tr(a),a)
def cong(a,x):return mm(mm(tr(x),a),x)
def subrows(a,i,j):return a[i:j]
def psdstrict(a):
    assert a==tr(a)
    w=[row[:] for row in a]
    for k in range(len(w)):
        d=w[k][k];assert d>0
        for i in range(k+1,len(w)):
            for j in range(k+1,len(w)):
                w[i][j]-=w[i][k]*w[k][j]/d

def rel(a,d,e=EPS):
    ix=[i for i,z in enumerate(d) if z]
    for i,z in enumerate(d):
        assert z>=0
        if not z: assert all(x==0 for x in a[i]) and all(row[i]==0 for row in a)
    if ix:
        b=block(a,ix,ix);D=diag([d[i] for i in ix])
        psdstrict(sub(b,mul(D,1-e)));psdstrict(sub(mul(D,1+e),b))

def abs_guard(a,w,e=EPS):
    ix=[i for i,z in enumerate(w) if z]
    for i,z in enumerate(w):
        if not z: assert all(x==0 for x in a[i]) and all(row[i]==0 for row in a)
    if ix:
        b=block(a,ix,ix);D=diag([w[i]*e for i in ix])
        psdstrict(add(D,b));psdstrict(sub(D,b))

def ldlt(a):
    n=len(a);l=eye(n);d=[]
    for j in range(n):
        d.append(a[j][j]-sum((l[j][k]**2*d[k] for k in range(j)),F(0)))
        assert d[-1]>0
        for i in range(j+1,n):
            l[i][j]=(a[i][j]-sum((l[i][k]*l[j][k]*d[k] for k in range(j)),F(0)))/d[-1]
    assert mm(mm(l,diag(d)),tr(l))==a
    return l,d

def whiten(a,q):
    l,ds=ldlt(a)
    x=rm(mm(inv(tr(l)),diag([sqfloor(1/d,q+20) for d in ds])),q)
    normguard(sub(cong(a,x),eye(len(a))),ETA/100)
    return x

def cap(a):
    z=max(x.denominator.bit_length()-1 for row in a for x in row)
    assert all(x.denominator&(x.denominator-1)==0 for row in a for x in row)
    return z
def centered(a,x):
    q,p=cap(a),cap(x);m=1<<(q+p+4);den=1<<(q+p)
    aa=[[int(v*(1<<q)) for v in row] for row in a]
    xx=[[int(v*(1<<p)) for v in row] for row in x]
    y=mm(a,x);assert all(abs(v)<=2 for row in y for v in row)
    c=mat(len(a),len(x[0]),lambda i,j:F((sum(aa[i][k]*(xx[k][j]%m) for k in range(len(x)))+m//2)%m-m//2,den))
    assert y==c
    counts['centered_feature_entries']+=len(a)*len(x[0])
    return y
def centered_cong(a,x):
    q,p=cap(a),cap(x);m=1<<(q+2*p+4);den=1<<(q+2*p)
    aa=[[F(int(v*(1<<q))%m) for v in row] for row in a]
    xx=[[F(int(v*(1<<p))%m) for v in row] for row in x]
    c=cong(aa,xx);y=cong(a,x)
    yy=mat(len(c),len(c),lambda i,j:F((int(c[i][j])+m//2)%m-m//2,den))
    assert y==yy and all(abs(v)<=2 for row in y for v in row)
    return y

def projector(q):
    return mm(mm(q,inv(gram(q))),tr(q))
def exact_kernel_of_T(kinv,w,kcoord,zeros):
    v=col(inv(kcoord),zeros)
    top=mul(mm(mm(kinv,w),v),-1/tt)
    return vcat(top,v)
def embed(v,q,nf,l,kcoord,weights,qbank):
    r=len(q[0]); n=len(nf[0]);rr=gram(q)
    eq=mm(mm(tr(q),v),nf);fq=mm(tr(q),nf)
    k=two(cong(v,q),rr,rr,zero(r,r))
    w=vcat(eq,fq)
    d=cong(v,nf);kinv=inv(k)
    s=sub(d,cong(kinv,w));assert s==cong(v,l)
    # Exact reference restricted forms in independently known graph coordinates.
    assert s==cong(diag(weights),kcoord)
    T=two(mul(k,tt*tt),mul(w,tt),mul(tr(w),tt),d)
    shear=two(eye(2*r),zero(2*r,n),mul(mm(tr(w),kinv),1/tt),eye(n))
    assert T==mm(mm(shear,two(mul(k,tt*tt),zero(2*r,n),zero(n,2*r),s)),tr(shear))
    counts['schur_embeddings']+=1
    pos=[i for i,z in enumerate(weights) if z]
    null=[i for i,z in enumerate(weights) if not z]
    if not pos:
        assert all(not x for row in s for x in row)
        return s,{i:col(eye(n),[i]) for i in range(n)},{i:F(0) for i in range(n)},None
    # Construct exact literal near-isometric low projected modes via the
    # block solve, then independently round an actual range coefficient bank.
    udes=vcat(zero(2*r,len(pos)),mm(col(tr(kcoord),pos),diag([1 if weights[i]>0 else -1 for i in pos])))
    if null:
        nt=exact_kernel_of_T(kinv,w,kcoord,null)
        assert mm(T,nt)==zero(2*r+n,len(null))
        pt=projector(nt)
        base=col(inv(kcoord),pos)
        vb=mm(base,diag([1/abs(weights[i]) for i in pos]))
        xd=vcat(mul(mm(mm(kinv,w),vb),-1/tt),vb)
        x_exact=mm(sub(eye(len(T)),pt),xd)
        assert mm(T,x_exact)==udes
        x=range_round(T,x_exact,qbank)
        assert mm(tr(nt),x)==zero(len(null),len(pos))
    else:
        vb=mm(col(inv(kcoord),pos),diag([1/abs(weights[i]) for i in pos]))
        xd=vcat(mul(mm(mm(kinv,w),vb),-1/tt),vb)
        assert mm(T,xd)==udes
        x=rm(xd,qbank)
    D=[rq(abs(weights[i]),qbank) for i in pos];assert min(D)>0
    ut=mm(T,x);vt=mm(x,diag(D))
    assert mm(T,vt)==mm(ut,diag(D))
    normguard(sub(gram(ut),eye(len(pos))),ETA)
    normguard(sub(gram(vt),eye(len(pos))),ETA)
    ue=sub(subrows(ut,2*r,2*r+n),mul(mm(mm(tr(w),kinv),subrows(ut,0,2*r)),1/tt))
    vl=subrows(vt,2*r,2*r+n)
    assert mm(s,vl)==mm(ue,diag(D))
    counts['exact_low_bank_identities']+=n*len(pos)
    if null:
        ps=projector(ue)
        vl=mm(ps,vl)
        zz=mm(sub(eye(n),ps),rm(col(inv(kcoord),null),90))
        assert mm(s,zz)==zero(n,len(null))
    else: zz=zero(n,0)
    assert mm(s,vl)==mm(ue,diag(D))
    normguard(sub(gram(vl),eye(len(pos))),ETA*2)
    normguard(sub(gram(ue),eye(len(pos))),ETA*2)
    if all(z>=0 for z in weights):
        rel(cong(s,vl),D,EPS/10)
        counts['exact_positive_support']+=len(pos)
    cols={idx:col(vl,[i]) for i,idx in enumerate(pos)}
    cols.update({idx:col(zz,[i]) for i,idx in enumerate(null)})
    dd={idx:D[i] for i,idx in enumerate(pos)}
    dd.update({idx:F(0) for idx in null})
    return s,cols,dd,(vl,ue,pos)

tt=F(1<<32)

def basis_cols(a):
    if not a or not a[0]:return []
    w=[row[:] for row in a];out=[];r=0
    for j in range(len(a[0])):
        k=next((k for k in range(r,len(w)) if w[k][j]),None)
        if k is None:continue
        w[r],w[k]=w[k],w[r]
        h=w[r][j];w[r]=[z/h for z in w[r]]
        for k in range(r+1,len(w)):
            h=w[k][j]
            if h:w[k]=[z-h*v for z,v in zip(w[k],w[r])]
        out.append(j);r+=1
        if r==len(w):break
    return out

def range_round(a,x,q):
    ix=basis_cols(a);b=col(a,ix)
    ir=basis_cols(tr(b));coeff=mm(inv([b[i] for i in ir]),[x[i] for i in ir])
    assert mm(b,coeff)==x
    return mm(b,rm(coeff,q))

def range_basis(a,qw):
    ix=basis_cols(a);b=col(a,ix)
    if not ix:return zero(len(a),0)
    # Choose rounding precision from literal dyadic bounds, not a spectral oracle.
    g=gram(b);height=max(abs(v.numerator).bit_length()+v.denominator.bit_length() for row in g for v in row)
    y=mm(b,whiten(g,qw))
    normguard(sub(gram(y),eye(len(ix))),ETA/100)
    return y

def ker_from(a,ref,qw=100):
    q=range_basis(tr(a),qw)
    p=sub(eye(len(ref)),projector(q)) if q[0] else eye(len(ref))
    z=mm(p,rm(ref,qw))
    assert mm(a,z)==zero(len(a),len(ref[0]))
    normguard(sub(gram(z),eye(len(ref[0]))),ETA/10)
    return q,rm(ref,qw),z

def signed_direct(v,l,kcoord,weights,qbank):
    # Q absent: compact symmetric S=N^T V N directly, exact actual range.
    s=cong(v,l);assert s==cong(diag(weights),kcoord)
    ix=[i for i,z in enumerate(weights) if z];null=[i for i,z in enumerate(weights) if not z]
    if not ix:return s,{}, {},None
    d=[rq(abs(weights[i]),qbank) for i in ix]
    xdes=mm(col(inv(kcoord),ix),diag([1/abs(weights[i]) for i in ix]))
    if null:
        nt=col(inv(kcoord),null)
        assert mm(s,nt)==zero(len(s),len(null))
        xd=mm(sub(eye(len(s)),projector(nt)),xdes)
        x=range_round(s,xd,qbank)
    else:x=rm(xdes,qbank)
    u=mm(s,x);v=mm(x,diag(d));assert mm(s,v)==mm(u,diag(d))
    normguard(sub(gram(u),eye(len(ix))),ETA)
    normguard(sub(gram(v),eye(len(ix))),ETA)
    counts['exact_low_bank_identities']+=len(s)*len(ix)
    return s,{i:col(v,[j]) for j,i in enumerate(ix)},{i:d[j] for j,i in enumerate(ix)},(v,u,ix)

cases=[
 # finite signs, number of simple infinity signs, #index2, #common
 ([1,-1],[],1,0),
 ([0],[1],0,0),
 ([-1],[],1,1),
 ([],[-1],1,1),
 ([],[1,-1],0,1),
 ([],[],0,2),
 ([1,-1],[],0,1),
 ([],[],2,0),
 ([1],[-1],1,0),
]
for trial,(sg,simple,dinf,cc) in enumerate(cases):
    f,u=len(sg),len(simple);n=f+u+2*dinf+cc;r=f+dinf
    isimp=list(range(f,f+u))
    iz=list(range(f+u,f+u+dinf));ie=list(range(f+u+dinf,f+u+2*dinf));ic=list(range(n-cc,n))
    kk=isimp+iz+ic; ff=list(range(f))
    q0=eye(n)
    for _ in range(n+1):
        if n>1:
            i,j=rng.sample(range(n),2);q0=mm(q0,rot(n,i,j))
    aa=[];bb=[]
    for i,ss in enumerate(sg):
        t=F(1,1<<(5+trial+2*(i if trial==0 else 0)))
        a,b=2*t/(1+t*t),(1-t*t)/(1+t*t)
        if trial%3==2 or (trial==0 and i==1): a,b=b,a
        if not ss:a,b=F(1),F(0)
        aa.append(a);bb.append(b)
    if trial==0:
        tt0=F(1,1<<7);a,b=2*tt0/(1+tt0*tt0),(1-tt0*tt0)/(1+tt0*tt0)
        aa=[a,b];bb=[b,a];counts['reciprocal_pairs']+=1
    lam=[ss*b/a for ss,a,b in zip(sg,aa,bb)]
    hc=zero(n,n);gc=zero(n,n)
    for i,z in enumerate(lam):hc[i][i]=z;gc[i][i]=F(1)
    for i,z in zip(isimp,simple):hc[i][i]=F(z)
    for i,j in zip(iz,ie):hc[i][j]=hc[j][i]=F(1);gc[j][j]=F(1)
    sh=eye(n)
    for i,j in zip(iz,ie):
        sh[i][j]=F(2+trial)
        for k in ff:sh[i][k]=F(-1)
    for i in isimp:
        for j in ff+ie:sh[i][j]=F(1+trial)
    assert cong(gc,sh)==gc
    den=lcm(*(x.denominator for row in q0 for x in row))*lcm(*(z.denominator for z in lam))
    sc=[F(den*(1<<(j*3+trial))) for j in range(n)]
    rr=mm(mm(sh,diag(sc)),tr(q0));rri=inv(rr)
    h=cong(hc,rr);g=cong(gc,rr)
    assert all(v.denominator==1 for row in h+g for v in row)
    c=cat([h,mul(g,-1)]);m=two(g,zero(n,n),zero(n,n),g)
    k0=add(m,gram(c))
    counts['pencils']+=1;counts['common_blocks']+=cc
    counts['multichain_blocks']+=int(dinf>1)
    counts['mixed_finite_simple_chain']+=int(bool(f and u and dinf))
    counts['infinite_simple']+=u;counts['infinite_two']+=dinf
    counts['finite_nonzero']+=sum(bool(z) for z in lam);counts['finite_zero']+=sum(not z for z in lam)
    # Independent exact common basis and projector.
    if cc:
        qs,ns,nc=ker_from(vcat(h,g),col(q0,ic),280)
        pc=sub(eye(n),projector(nc))
        assert mm(h,nc)==mm(g,nc)==zero(n,cc)
    else:nc=zero(n,0);pc=eye(n)
    if r:
        # Exact graph mass-normalized reference from canonical, projected
        # off the known null mass in physical coordinates.
        wtop=cat([mm(col(rri,ff),diag(aa))] if f else [zero(n,0)])
        wbot=mm(col(rri,ff),diag([s*v for s,v in zip(sg,bb)])) if f else zero(n,0)
        wt=cat([wtop,col(rri,iz)]);wb=cat([wbot,col(rri,ie)])
        wg=vcat(mm(pc,wt),mm(projector(col(q0,ff+ie)),wb))
        assert mm(c,wg)==zero(n,r)
        assert cong(m,wg)==eye(r)
        qmass=range_basis(k0,520)
        assert len(qmass[0])==n+r-cc
        ksmall=cong(k0,qmass)
        # Ordinary dyadic whitening of the range metric.
        qheight=max(abs(z.numerator).bit_length()+z.denominator.bit_length() for row in ksmall for z in row)
        xsmall=whiten(ksmall,320)
        x=mm(qmass,xsmall)
        dbar=centered(c,x);abar=centered_cong(two(g,zero(n,n),zero(n,n),zero(n,n)),x)
        bbar=centered_cong(two(zero(n,n),zero(n,n),zero(n,n),g),x)
        jbar=centered_cong(mul(two(zero(n,n),g,g,zero(n,n)),F(1,2)),x)
        assert add(add(abar,bbar),gram(dbar))==cong(k0,x)
        q=range_basis(tr(dbar),220)
        assert len(q[0])==n-cc
        nf=rm(mm(mm(inv(gram(x)),tr(x)),wg),100)
        l=mm(sub(eye(len(x[0])),projector(q)),nf)
        assert mm(dbar,l)==zero(n,r)
        phys=mm(x,l);kc=mm(mm(tr(wg),m),phys)
        assert phys==mm(wg,kc)
        normguard(sub(kc,eye(r)),ETA/10)
        th=[z*z for z in aa]+[F(0)]*dinf;ph=[z*z for z in bb]+[F(1)]*dinf
        mu=[s*a*b for s,a,b in zip(sg,aa,bb)]+[F(0)]*dinf
        sa,ac,ad,_=embed(abar,q,nf,l,kc,th,220)
        sb,bc,bd,_=embed(bbar,q,nf,l,kc,ph,220)
        sj,jc,jd,_=embed(jbar,q,nf,l,kc,mu,220)
        lo=[i for i,z in enumerate(th) if z<F(1,2)]
        vv=cat([ac[i] if i in lo else bc[i] for i in range(r)])
        thh=[ad[i] if i in lo else 1-bd[i] for i in range(r)];phh=[1-z for z in thh]
        rel(cong(sa,vv),thh);rel(cong(sb,vv),phh);counts['simultaneous_positive_forms']+=2
        ip=[i for i,z in enumerate(mu) if z>0]
        sp=projector(cat([jc[i] for i in ip])) if ip else zero(r,r)
        groups={}
        for i in range(f):groups.setdefault(th[i],[]).append(i)
        for group in groups.values():
            if len(group)==2 and sg[group[0]]*sg[group[1]]==-1:
                assert thh[group[0]]==thh[group[1]]
                oo=rm(rot(2,0,1),90)
                mixed=mm(col(vv,group),oo)
                co=cong(sp,mixed)
                assert abs(co[0][0]+co[1][1]-1)<F(1,4)
                restored=mm(mixed,tr(oo))
                for i,j in enumerate(group):
                    for z in range(r): vv[z][j]=restored[z][i]
                counts['actual_mixed_sign_rotations']+=1
                counts['sign_projector_counts']+=1
            else:
                for i in group:
                    v=col(vv,[i]);z=cong(sp,v)[0][0]
                    assert abs(z-int(sg[i]>0))<F(1,4);counts['sign_projector_counts']+=1
        rel(cong(sa,vv),thh);rel(cong(sb,vv),phh)
        p=mm(phys,vv);fx,ey=p[:n],p[n:]
        assert mm(h,fx)==mm(g,ey)
        counts['exact_graph_columns']+=r
        if f:
            al=[sqfloor(thh[i],140) for i in range(f)]
            bl=[sqfloor(phh[i],140) for i in range(f)]
            lab=[s*b/a for s,a,b in zip(sg,al,bl)]
            yf0=mm(col(fx,ff),diag([1/z for z in al]))
            fnz=[i for i in ff if lab[i]]
            zf0=mm(col(ey,fnz),diag([F(sg[i],bl[i]) for i in fnz])) if fnz else zero(n,0)
            for i,z in enumerate(lab):
                if z: assert abs(z-lam[i])<=EPS*abs(lam[i]);counts['relative_eigenvalues']+=1
                else: assert lam[i]==0
        else:yf0=zero(n,0);zf0=zero(n,0);lab=[];fnz=[]
        if dinf:
            ids=list(range(f,r));xi=col(fx,ids);yi0=col(ey,ids)
            assert mm(g,xi)==zero(n,dinf) and mm(h,xi)==mm(g,yi0)
            mi=cong(g,yi0);normguard(sub(mi,eye(dinf)),EPS)
            gy=cong(h,yi0)
            counts['nontrivial_chain_gauges']+=int(any(z for row in gy for z in row))
            yi=sub(yi0,mul(mm(mm(xi,inv(mi)),gy),F(1,2)))
            wi=cat([xi,yi]);hi=two(zero(dinf,dinf),mi,mi,zero(dinf,dinf))
            assert cong(h,wi)==hi and cong(g,wi)==two(zero(dinf,dinf),zero(dinf,dinf),zero(dinf,dinf),mi)
            pi=sub(eye(n),mm(mm(mm(wi,inv(hi)),tr(wi)),h))
            assert mm(pi,pi)==pi and mm(h,pi)==mm(tr(pi),h)
            assert mm(g,pi)==mm(tr(pi),g)==sub(g,mm(mm(mm(mm(g,yi),inv(mi)),tr(yi)),g))
            assert mm(pi,wi)==zero(n,2*dinf)
            counts['exact_HG_projection_tests']+=3
        else:
            xi=yi=zero(n,0);wi=zero(n,0);mi=zero(0,0);pi=eye(n)
    else:
        yf0=zf0=zero(n,0);lab=[];fnz=[];xi=yi=wi=zero(n,0);mi=zero(0,0);pi=eye(n)
    if u:
        qg,ng,lg=ker_from(g,col(q0,kk),280)
        kg=mm(tr(col(q0,kk)),lg)
        normguard(sub(kg,eye(len(kk))),ETA/10)
        B=1<<(max(abs(v.numerator).bit_length() for row in h for v in row)+n.bit_length()+2)
        hg=mul(h,F(1,B))
        wg=[F(simple[isimp.index(i)]*sc[i]**2,B) if i in isimp else F(0) for i in kk]
        assert cong(hg,lg)==cong(diag(wg),kg)
        if qg[0]:ks,kc2,kd,kbank=embed(hg,qg,ng,lg,kg,wg,220)
        else:ks,kc2,kd,kbank=signed_direct(hg,lg,kg,wg,220)
        ix0=[i for i,z in enumerate(wg) if z]
        roots=[sqfloor(B*kd[i],140) for i in ix0]
        u0=mm(mm(lg,cat([kc2[i] for i in ix0])),diag([1/z for z in roots]))
        ho=cong(h,u0)
        normguard(sub(ho,diag(simple)),EPS);assert mm(g,u0)==zero(n,u)
        us=mm(mm(pi,pc),u0);hinf=cong(h,us)
        assert hinf==ho and mm(g,us)==zero(n,u)
        ps=sub(eye(n),mm(mm(mm(us,inv(hinf)),tr(us)),h))
        assert mm(ps,ps)==ps and mm(h,ps)==mm(tr(ps),h)
        assert mm(g,ps)==g==mm(tr(ps),g)
        assert mm(pi,ps)==mm(ps,pi)
        counts['actual_signed_kernel_embeddings']+=1
        counts['exact_HG_projection_tests']+=3
    else:us=zero(n,0);hinf=zero(0,0);ps=eye(n)
    proj=mm(mm(ps,pi),pc)
    yf=mm(proj,yf0);zf=mm(proj,zf0)
    if f:
        normguard(sub(cong(g,yf),eye(f)),EPS)
        ref=col(rri,ff)
        ae=cong(g,sub(yf,ref))
        assert sum(ae[i][i] for i in range(f))<=EPS**2
        counts['matched_g_frame_checks']+=1
        hf=cong(h,yf);abs_guard(sub(hf,diag(lab)),[abs(z) for z in lab])
        if fnz:
            assert mm(h,col(yf,fnz))==mm(mm(g,zf),diag([lab[i] for i in fnz]))
            normguard(sub(cong(g,zf),eye(len(fnz))),EPS)
            relerr=sub(col(yf,fnz),zf)
            ee=cong(g,relerr);assert sum(ee[i][i] for i in range(len(fnz)))<=EPS**2
            counts['literal_paired_residuals']+=1
        for i,z in enumerate(lab):
            if not z:
                assert mm(h,col(yf,[i]))==zero(n,1)
                counts['zero_modes']+=1
        counts['signed_relative_forms']+=1
    P=cat([yf,us,wi,nc]);assert len(P)==n and len(P[0])==n
    assert mm(P,inv(P))==eye(n)
    hp,gp=cong(h,P),cong(g,P)
    bounds=[f,u,2*dinf,cc];st=0
    for k,b0 in enumerate(bounds):
        if b0:
            end=st+b0
            for i in range(st,end):
                for j in range(n):
                    if j<st or j>=end:assert hp[i][j]==gp[i][j]==0
            if k==1:assert block(gp,list(range(st,end)),list(range(st,end)))==zero(b0,b0)
            if k==3:assert all(hp[i][j]==gp[i][j]==0 for i in range(st,end) for j in range(n))
        st+=b0
    counts['exact_full_block_separations']+=1
    counts['exact_frame_inversions']+=1
assert counts['nontrivial_chain_gauges']>0 and counts['actual_mixed_sign_rotations']>0
assert counts['multichain_blocks']>0 and counts['mixed_finite_simple_chain']>0
print(json.dumps(counts,sort_keys=True,indent=2))
