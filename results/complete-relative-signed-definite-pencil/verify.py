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
counts=dict(pencils=0,exact_graph_columns=0,centered_feature_entries=0,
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
        tplus=inv(add(T,pt))
        x_exact=mm(tplus,udes)
        assert mm(T,x_exact)==udes
        x=mm(T,rm(mm(tplus,x_exact),qbank))
        assert mm(tr(nt),x)==zero(len(null),len(pos))
    else:
        x=rm(mm(inv(T),udes),qbank)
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
for trial in range(6):
    n=2 if trial<4 else 3
    t=F(1,1<<(8+2*trial))
    a,b=2*t/(1+t*t),(1-t*t)/(1+t*t)
    aa=[a,a];bb=[b,b];sg=[1,-1]
    if trial==1: aa=[b,b];bb=[a,a]
    if trial==2: aa=[a,b];bb=[b,a];counts['reciprocal_pairs']+=1
    if trial==3: aa=[F(1),a];bb=[F(0),b];sg=[0,-1]
    if trial==4: aa=[a,a,F(1)];bb=[b,b,F(0)];sg=[1,-1,0]
    if trial==5: aa=[a,b,b];bb=[b,a,a];sg=[-1,1,-1];counts['reciprocal_pairs']+=1
    lam=[s*v/u for s,u,v in zip(sg,aa,bb)]
    q0=eye(n)
    for _ in range(n+1):
        i,j=rng.sample(range(n),2);q0=mm(q0,rot(n,i,j))
    den=lcm(*(x.denominator for row in q0 for x in row))*lcm(*(z.denominator for z in lam))
    rr=mm(diag([F(den*(1<<(j*(10+trial)))) for j in range(n)]),tr(q0))
    g=gram(rr);h=cong(diag(lam),rr)
    assert all(x.denominator==1 for row in g+h for x in row)
    c=cat([h,mul(g,-1)]);m=two(g,zero(n,n),zero(n,n),g)
    k0=add(m,gram(c))
    qm=2*max(abs(v.numerator).bit_length() for row in k0 for v in row)+80
    x=whiten(k0,qm)
    dbar=centered(c,x)
    abar=centered_cong(two(g,zero(n,n),zero(n,n),zero(n,n)),x)
    bbar=centered_cong(two(zero(n,n),zero(n,n),zero(n,n),g),x)
    jbar=centered_cong(mul(two(zero(n,n),g,g,zero(n,n)),F(1,2)),x)
    assert add(add(abar,bbar),gram(dbar))==cong(k0,x)
    q=centered(tr(dbar),whiten(mm(dbar,tr(dbar)),150))
    normguard(sub(gram(q),eye(n)),ETA/100)
    assert mm(dbar,q)!=zero(n,n)
    # Independently known exact graph isometries, not computed via the solver.
    wtrue=vcat(mm(inv(rr),diag(aa)),mm(inv(rr),diag([s*z for s,z in zip(sg,bb)])))
    assert gram(mm(two(rr,zero(n,n),zero(n,n),rr),wtrue))==eye(n)
    assert mm(c,wtrue)==zero(n,n)
    nf=rm(mm(inv(x),wtrue),100)
    l=mm(sub(eye(2*n),projector(q)),nf)
    assert mm(dbar,l)==zero(n,n)
    phys=mm(x,l)
    assert mm(c,phys)==zero(n,n)
    kc=mm(diag([1/z for z in aa]),mm(rr,subrows(phys,0,n)))
    assert phys==mm(wtrue,kc)
    normguard(sub(kc,eye(n)),ETA/10)
    normguard(sub(gram(kc),eye(n)),ETA/10)
    theta=[z*z for z in aa];phi=[z*z for z in bb];mu=[s*u*v for s,u,v in zip(sg,aa,bb)]
    sa,ac,ad,ab=embed(abar,q,nf,l,kc,theta,260)
    sb,bc,bd,bbank=embed(bbar,q,nf,l,kc,phi,260)
    sj,jc,jd,jbank=embed(jbar,q,nf,l,kc,mu,260)
    lo=[i for i,z in enumerate(theta) if z<F(1,2)]
    vv=cat([ac[i] if i in lo else bc[i] for i in range(n)])
    th=[ad[i] if i in lo else 1-bd[i] for i in range(n)];ph=[1-z for z in th]
    rel(cong(sa,vv),th);rel(cong(sb,vv),ph)
    counts['simultaneous_positive_forms']+=2
    # Sign compression against actual low signed reference banks from J.
    ipos=[i for i,z in enumerate(mu) if z>0]
    pp=projector(cat([jc[i] for i in ipos])) if ipos else zero(n,n)
    groups={}
    for i in range(n): groups.setdefault(theta[i],[]).append(i)
    for _,grp in groups.items():
        frame=col(vv,grp)
        if len(grp)==2 and sg[grp[0]]*sg[grp[1]]==-1:
            # Intentional genuine mixed opposite-sign degenerate cluster.
            o=rm(rot(2,0,1),90);frame=mm(frame,o)
            count=sum(cong(pp,frame)[i][i] for i in range(2))
            assert abs(count-1)<F(1,4)
            assert all(th[j]==th[grp[0]] for j in grp)
            # Known exact sign rotation is a reference to the calculated projector.
            signbasis=mm(frame,tr(o))
            for local,i in enumerate(grp):
                for row in range(n): vv[row][i]=signbasis[row][local]
            counts['actual_mixed_sign_rotations']+=1
        else:
            ct=cong(pp,frame)
            count=sum(ct[i][i] for i in range(len(grp)))
            assert abs(count-sum(sg[i]>0 for i in grp))<F(1,4)
        counts['sign_projector_counts']+=1
    rel(cong(sa,vv),th);rel(cong(sb,vv),ph)
    p=mm(phys,vv);fx,ey=p[:n],p[n:]
    assert mm(h,fx)==mm(g,ey)
    al=[sqfloor(z,180) for z in th];bl=[sqfloor(z,180) for z in ph]
    assert all(al)
    lab=[s*b/a for s,a,b in zip(sg,al,bl)]
    Y=mm(fx,diag([1/z for z in al]))
    ix=[i for i,z in enumerate(lab) if z]
    Z=mm(col(ey,ix),diag([F(sg[i],bl[i]) for i in ix]))
    assert mm(h,col(Y,ix))==mm(mm(g,Z),diag([lab[i] for i in ix]))
    for i,z in enumerate(lab):
        if z:
            assert abs(z-lam[i])<=EPS*abs(lam[i]);counts['relative_eigenvalues']+=1
        else:
            assert lam[i]==0 and mm(h,col(Y,[i]))==zero(n,1);counts['zero_modes']+=1
    normguard(sub(gram(mm(rr,Y)),eye(n)),EPS)
    normguard(sub(gram(mm(rr,Z)),eye(len(ix))),EPS)
    normguard(mm(rr,sub(Z,col(Y,ix))),EPS)
    normguard(sub(mm(rr,Y),eye(n)),EPS)
    abs_guard(sub(cong(h,Y),diag(lab)),[abs(z) for z in lab])
    counts['signed_relative_forms']+=1;counts['literal_paired_residuals']+=1
    counts['matched_g_frame_checks']+=2
    counts['exact_graph_columns']+=n;counts['pencils']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
