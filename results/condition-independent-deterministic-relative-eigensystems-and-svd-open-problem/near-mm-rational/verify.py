#!/usr/bin/env python3
"""Exact original-prefix, tridiagonal scalar-filter and on-demand column controls."""
from sympy.polys.domains import QQ_I as K, QQ
import json
from itertools import product
from math import lcm

def z(x=0,y=0): return K(QQ(x),QQ(y))
def cj(x): return K(x.x,-x.y)
def rr(x):
    assert not x.y
    return x.x
def sq(x): return rr(x*cj(x))
def zeros(m,n):return [[z() for _ in range(n)] for _ in range(m)]
def eye(n):return [[z(i==j) for j in range(n)]for i in range(n)]
def diag(v):return [[z(v[i]) if i==j else z() for j in range(len(v))]for i in range(len(v))]
def star(a):return [[cj(x) for x in r]for r in zip(*a)]
def add(a,b):return [[x+y for x,y in zip(r,s)]for r,s in zip(a,b)]
def scale(a,c):return [[x*c for x in r]for r in a]
def sub(a,b):return add(a,scale(b,z(-1)))
def mm(a,b):return [[sum((x*y for x,y in zip(r,s)),z())for s in zip(*b)]for r in a]
def mul(*a):
    w=a[0]
    for b in a[1:]:w=mm(w,b)
    return w
def col(a,inds):return [[r[i]for i in inds]for r in a]
def vcat(a,b):return [r+s for r,s in zip(a,b)]
def inner(a,b):return mm(star(a),b)[0][0]
def gram(a):return mm(star(a),a)
def inv(a):
    n=len(a);w=[r[:]+s for r,s in zip(a,eye(n))]
    for j in range(n):
        p=next(i for i in range(j,n)if w[i][j]);w[p],w[j]=w[j],w[p]
        q=w[j][j];w[j]=[x/q for x in w[j]]
        for k in range(n):
            if k!=j:
                p=w[k][j];w[k]=[x-p*y for x,y in zip(w[k],w[j])]
    return [r[n:] for r in w]
def det(a):
    n=len(a);w=[r[:]for r in a];d=z(1)
    for j in range(n):
        p=next((i for i in range(j,n)if w[i][j]),None)
        if p is None:return z()
        if p!=j:w[p],w[j]=w[j],w[p];d=-d
        q=w[j][j];d*=q
        for i in range(j+1,n):
            x=w[i][j]/q
            for k in range(j+1,n):w[i][k]-=x*w[j][k]
    return d
def denom(x):return lcm(int(x.x.denominator),int(x.y.denominator))
def clear(a):
    d=lcm(*(denom(x)for r in a for x in r))
    return scale(a,z(d)),d
def integral(a):return all(denom(x)==1 for r in a for x in r)
def giv(n,i,j,t,phase):
    a=eye(n);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    a[i][i]=a[j][j]=z(c);a[i][j]=-z(s)*cj(phase);a[j][i]=z(s)*phase
    return a
count={}
def check(label,cond):
    assert cond,label
    count[label]=count.get(label,0)+1

def lanczos(M):
    n=len(M);I=eye(n);C=zeros(n,0);d=z(1);T=[];W=zeros(n,0)
    blocks=[];chosen=0;idx=0
    while chosen<n:
        assert idx<n
        c=col(I,[idx]);idx+=1;size=0
        while chosen<n:
            s=inner(c,c)
            if chosen:
                p=mm(star(C),c)
                dnew=d*s-inner(p,mm(T,p))
            else:dnew=s
            check('candidate_actual_original_det',dnew==det(gram(vcat(C,c))))
            if not dnew:break
            check('positive_independent_original',rr(dnew)>0)
            if chosen:
                Tp=mm(T,p)
                w=sub(c,scale(mm(C,Tp),1/d))
                top=scale(add(scale(T,dnew),mm(Tp,star(Tp))),1/d)
                Tnew=[r+[-x[0]]for r,x in zip(top,Tp)]+[star(scale(Tp,z(-1)))[0]+[d]]
            else:w=c;Tnew=[[z(1)]]
            C=vcat(C,c);W=vcat(W,w);d=dnew;T=Tnew
            check('integer_bordered_adjugate',integral(T) and denom(d)==1 and mm(T,gram(C))==scale(eye(chosen+1),d))
            check('actual_raw_orthogonality',all(not x for i,r in enumerate(gram(W))for j,x in enumerate(r)if i!=j))
            # Compare actual residual to direct original prefix projection.
            if chosen:
                cp=col(C,list(range(chosen)))
                check('literal_original_prefix_residual',w==sub(c,mul(cp,inv(gram(cp)),star(cp),c)))
            chosen+=1;size+=1;c=mm(M,c)
        if size:blocks.append(size)
    check('actual_complete_orthogonal_bank',len(W[0])==n and det(W)!=z())
    g=[gram(W)[i][i]for i in range(n)]
    G=diag([rr(x)for x in g])
    J=mul(inv(G),star(W),M,W)
    check('actual_tridiagonal_similarity',mm(W,J)==mm(M,W) and mul(star(J),G)==mm(G,J))
    check('actual_real_tridiagonal',all(not x.y and (abs(i-j)<=1 or not x)for i,r in enumerate(J)for j,x in enumerate(r)))
    offset=0
    for b in blocks:
        for i in range(offset,offset+b-1):
            check('literal_monic_lanczos_coefficients',J[i+1][i]==z(1) and J[i][i+1]==g[i+1]/g[i])
        if offset+b<n:
            i=offset+b-1
            check('exact_breakdown_zero_blocks',not J[i+1][i] and not J[i][i+1])
        offset+=b
    return W,G,J,blocks

# Ascending real rational coefficient polynomials.
def trim(a):
    a=list(map(QQ,a))
    while len(a)>1 and not a[-1]:a.pop()
    return a
def pzero(a):return len(a)==1 and not a[0]
def padd(a,b):
    v=[QQ(0)]*max(len(a),len(b))
    for i,x in enumerate(a):v[i]+=x
    for i,x in enumerate(b):v[i]+=x
    return trim(v)
def pscale(a,c):return trim([x*c for x in a])
def psub(a,b):return padd(a,pscale(b,QQ(-1)))
def pmul(a,b):
    v=[QQ(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return trim(v)
def pdiv(a,b):
    a=trim(a);b=trim(b)
    assert not pzero(b)
    q=[QQ(0)]*max(1,len(a)-len(b)+1)
    while len(a)>=len(b) and not pzero(a):
        i=len(a)-len(b);x=a[-1]/b[-1];q[i]=x
        for j,y in enumerate(b):a[i+j]-=x*y
        a=trim(a)
    return trim(q),a
def mod(a,p):return pdiv(a,p)[1]
def prodmod(a,b,p):return mod(pmul(a,b),p)
def invmod(a,p):
    x,y=p,mod(a,p);s,t=[QQ(0)],[QQ(1)]
    while not pzero(y):
        q,r=pdiv(x,y);x,y=y,r;s,t=t,psub(s,pmul(q,t))
    assert len(x)==1 and x[0]
    b=mod(pscale(s,1/x[0]),p)
    check('scalar_modular_bezout',prodmod(a,b,p)==[QQ(1)])
    return b
def powmod(a,k,p):
    b=[QQ(1)]
    while k:
        if k%2:b=prodmod(b,a,p)
        k//=2
        if k:a=prodmod(a,a,p)
    return b
def peval(a,x):
    r=QQ(0)
    for c in reversed(a):r=r*x+c
    return r
def shift(a,t):
    b=[QQ(0)]
    for x in reversed(a):b=padd(pmul(b,[t,QQ(1)]),[x])
    return b
def variation(a):
    s=[(x>0)-(x<0)for x in a if x]
    return sum(u!=v for u,v in zip(s,s[1:]))
def continuant(J):
    pre=[QQ(1)];cur=[-rr(J[0][0]),QQ(1)]
    for i in range(1,len(J)):
        nxt=psub(pmul([-rr(J[i][i]),QQ(1)],cur),pscale(pre,rr(J[i][i-1]*J[i-1][i])))
        pre,cur=cur,nxt
    return cur
def evalmat(p,J):
    n=len(J);w=zeros(n,n)
    for x in reversed(p):w=add(mm(J,w),scale(eye(n),z(x)))
    return w
def oncol(p,J,i):
    n=len(J);w=zeros(n,1)
    for x in reversed(p):
        # Actual tridiagonal Horner: do not multiply a dense matrix.
        w=[[sum((J[r][j]*w[j][0]for j in range(max(0,r-1),min(n,r+2))),z())+z(x if r==i else 0)]for r in range(n)]
    return w

def filter_x(p,s,lo,hi,K0):
    a=prodmod([QQ(0),QQ(1)],invmod([s,QQ(1)],p),p)
    u=psub([QQ(1)],a)
    def step(c):
        m=psub(a,[c])
        v=powmod(padd([QQ(1)],m),K0,p);w=powmod(psub([QQ(1)],m),K0,p)
        return prodmod(v,invmod(padd(v,w),p),p)
    l=step(lo/(s+lo));r=step(hi/(s+hi))
    return prodmod(prodmod(a,u,p),prodmod(l,psub([QQ(1)],r),p),p)
def filter_dense(J,s,lo,hi,K0):
    n=len(J);I=eye(n);a=mm(J,inv(add(J,scale(I,z(s)))));u=sub(I,a)
    def mpow(b,k):
        a=I
        for _ in range(k):a=mm(a,b)
        return a
    def step(c):
        m=sub(a,scale(I,z(c)))
        v=mpow(add(I,m),K0);w=mpow(sub(I,m),K0)
        return mm(v,inv(add(v,w)))
    return mul(a,u,step(lo/(s+lo)),sub(I,step(hi/(s+hi))))

# Balanced threshold LDL. All exact row/Schur comparisons use the literal Gram.
def rec_threshold(B, g, threshold, quota=None, strict=False):
    n=len(B);L=zeros(n,n);D=[];sel=[];diagres=[rr(B[i][i])for i in range(n)]
    def accepted(x):return x>threshold if strict else x>=threshold
    def step(ids):
        if not ids or quota is not None and len(sel)>=quota:return
        if len(ids)==1:
            i=ids[0]
            I=sel[:]
            if I:
                S=[[B[a][b]for b in I]for a in I];x=[[B[a][i]]for a in I]
                true=rr(B[i][i]-mul(star(x),inv(S),x)[0][0])
            else:true=rr(B[i][i])
            check('recursive_threshold_literal_residual',diagres[i]==true)
            if accepted(true/g[i]):
                assert true>0
                L[i][len(sel)]=z(1)
                D.append(true);sel.append(i)
                dnew=det([[B[a][b]for b in sel]for a in sel])
                check('recursive_threshold_original_pivot_det',rr(dnew)>0 and dnew==z(prod(D)))
            return
        split=len(ids)//2;left=ids[:split];right=ids[split:]
        old=len(sel);oldI=sel[:];step(left)
        if quota is not None and len(sel)>=quota:return
        new=len(sel)
        for i in right:
            # One batched Schur cross block, written in scalar notation.
            x=[B[i][sel[j]]-sum((L[i][h]*z(D[h])*cj(L[sel[j]][h])for h in range(old)),z())for j in range(old,new)]
            if old:
                bb=[[B[a][b]for b in oldI]for a in oldI]
                xx=[[B[a][i]]for a in oldI]
                for j,q in enumerate(sel[old:new]):
                    yy=[[B[a][q]]for a in oldI]
                    check('batch_cross_actual_original_schur',x[j]==B[i][q]-mul(star(xx),inv(bb),yy)[0][0])
            # Solve S_{R,I_L} = L_{R,I_L} D_{I_L} L_{I_L,I_L}*.
            for j in range(old,new):
                L[i][j]=(x[j-old]-sum((L[i][h]*z(D[h])*cj(L[sel[j]][h])for h in range(old,j)),z()))/z(D[j])
                diagres[i]-=sq(L[i][j])*D[j]
                detp=det([[B[a][b]for b in sel[:j+1]]for a in sel[:j+1]])
                if integral(B):check('recursive_threshold_canonical_minor',denom(L[i][j]*detp)==1)
            check('batch_residual_nonnegative',diagres[i]>=0)
        step(right)
    def prod(xs):
        a=QQ(1)
        for x in xs:a*=x
        return a
    step(list(range(n)))
    S=[[B[i][j]for j in sel]for i in sel]
    Ls=[[L[i][j]for j in range(len(sel))]for i in sel]
    if sel:
        check('recursive_threshold_literal_LDL',S==mul(Ls,diag(D),star(Ls)))
    return sel,Ls,D

def direct_threshold(B,g,threshold,quota=None,strict=False):
    sel=[]
    for i in range(len(B)):
        if quota is not None and len(sel)>=quota:break
        x=[[B[j][i]]for j in sel]
        d=rr(B[i][i]-mul(star(x),inv([[B[j][k]for k in sel]for j in sel]),x)[0][0])if sel else rr(B[i][i])
        good=d/g[i]>threshold if strict else d/g[i]>=threshold
        if good:sel.append(i)
    return sel

# Direct original Krylov branching and compare monic raw residuals to sequential procedure.
def kgb(M):
    n=len(M);blocks=[[(0,col(eye(n),[i]))]for i in range(n)];power=M;size=1
    while any(len(b)==size for b in blocks):
        src=[]
        for i,b in enumerate(blocks):
            if len(b)==size:
                ext=b+[(j+size,mm(power,v))for j,v in b]
            else:ext=b
            src += [(i,j,v)for j,v in ext]
        full=zeros(n,0)
        for i,j,v in src:full=vcat(full,v)
        B=gram(full)
        selected,L,D=rec_threshold(B,[QQ(1)]*len(src),QQ(0),strict=True)
        check('branching_rank_profile_literal',selected==direct_threshold(B,[QQ(1)]*len(src),QQ(0),strict=True))
        blocks=[[]for _ in range(n)]
        for t in selected:
            i,j,v=src[t];blocks[i].append((j,v))
        for b in blocks:check('branching_prefix_literal',[j for j,v in b]==list(range(len(b))))
        check('branching_rank_n',sum(map(len,blocks))==n)
        size*=2;power=mm(power,power)
        assert size<=4*n
    C=zeros(n,0)
    for b in blocks:
        for j,v in b:C=vcat(C,v)
    selected,L,D=rec_threshold(gram(C),[QQ(1)]*n,QQ(0),strict=True)
    check('branching_final_complete',selected==list(range(n)))
    W=mm(C,inv(star(L)))
    check('branching_final_raw_gram',gram(W)==diag(D))
    return W,[len(b)for b in blocks if b]

# Prefix/suffix continuants and explicit balanced transposed row functional.
P0=[QQ(0)];P1=[QQ(1)]
def matp_mul(a,b):
    return [[padd(pmul(a[i][0],b[0][j]),pmul(a[i][1],b[1][j])) for j in range(2)]for i in range(2)]
def conts(J):
    n=len(J);p=[P1];prev=P0
    for i in range(n):
        nxt=psub(pmul([-rr(J[i][i]),QQ(1)],p[-1]),pscale(prev,rr(J[i][i-1]*J[i-1][i])if i else QQ(0)))
        prev=p[-1];p.append(nxt)
    return p
def transfer_tree(J,l,r):
    if r-l==1:
        j=l;b=rr(J[j][j-1]*J[j-1][j])if j else QQ(0)
        T=[[[-rr(J[j][j]),QQ(1)],[-b]],[P1,P0]]
        return (l,r,T,None,None)
    m=(l+r)//2;L=transfer_tree(J,l,m);R=transfer_tree(J,m,r)
    return(l,r,matp_mul(R[2],L[2]),L,R)
def dot(a,b):return sum((x*y for x,y in zip(a,b)),QQ(0))
def transpose_cont(tree,ell):
    n=tree[1]-tree[0]
    ans=[QQ(0)]*(n+1);ans[0]=ell[0]
    def back(node,v):
        l,r,P,L,R=node
        if r-l==1:
            ans[l+1]=dot(P[0][0],v[0])+dot(P[0][1],v[1])
            return
        back(L,[w[:L[1]-L[0]+1]for w in v])
        k=R[1]-R[0]
        vR=[]
        for a in range(2):
            vR.append([sum((P0c*v[b][i+j]for b in range(2)for j,P0c in enumerate(L[2][a][b])if i+j<len(v[b])),QQ(0))for i in range(k+1)])
        back(R,vR)
    back(tree,[ell+[QQ(0)]*max(0,n+1-len(ell)),[QQ(0)]*(n+1)])
    return ans
def revmat(a):return [r[::-1]for r in a[::-1]]
def invseries(revp,n):
    assert revp[0]==1
    v=[QQ(1)]
    for k in range(1,n):v.append(-sum((revp[j]*v[k-j]for j in range(1,k+1)if j<len(revp)),QQ(0)))
    return v
def functional(f,p,n):
    v=invseries(list(reversed(p)),n)
    return [sum((x*v[i+j-n+1]for i,x in enumerate(f)if 0<=i+j-n+1<n),QQ(0))for j in range(n)]
def contract(ell,h):
    n=len(ell)
    return [sum((v*ell[i+j]for j,v in enumerate(h)if i+j<n),QQ(0))for i in range(n)]
def col_cont(f,J,i):
    n=len(J);pp=conts(J);rJ=revmat(J);qq=conts(rJ);p=pp[-1]
    ell=functional(f,p,n)
    up=contract(ell,qq[n-i-1])
    dn=contract(ell,pp[i])
    uvals=transpose_cont(transfer_tree(J,0,n),up)
    dvals=transpose_cont(transfer_tree(rJ,0,n),dn)
    ans=[QQ(0)]*n;path=QQ(1)
    for r in range(i,-1,-1):
        if r<i:path*=rr(J[r][r+1])
        ans[r]=path*uvals[r]
    path=QQ(1)
    for r in range(i,n):
        if r>i:path*=rr(J[r][r-1])
        ans[r]=path*dvals[n-r-1]
    return [[z(x)]for x in ans]

# Low-degree rational inverse without high-degree extended gcd.
def low_inv(d,p):
    q,r=pdiv(p,d);assert len(d)<=3 and not pzero(r)
    a,b=d,r;v,w=[QQ(0)],[QQ(1)];s,t=[QQ(1)],[QQ(0)]
    while not pzero(b):
        qq,rr0=pdiv(a,b);a,b=b,rr0
        v,w=w,psub(v,pmul(qq,w));s,t=t,psub(s,pmul(qq,t))
    assert len(a)==1 and a[0]
    # v multiplies r, s multiplies d.
    c=mod(pscale(psub(s,pmul(v,q)),1/a[0]),p)
    check('literal_low_degree_modular_inverse',prodmod(c,d,p)==[QQ(1)])
    return c
def coarse_poly(p,s,c,a):
    # z=F−c; denominator degree ≤2.
    n=[-c*s,1-c];d=[s,QQ(1)];ans=P0;t=QQ(1)
    while True:
        den=padd(pmul(n,n),pscale(pmul(d,d),t*t))
        num=pscale(pmul(n,d),t)
        ans=padd(ans,prodmod(num,low_inv(den,p),p))
        if t<=a:break
        t/=2
    return pscale(mod(ans,p),QQ(1,8))
def refine_poly(r,p,j):
    for _ in range(j):r=pscale(psub(pscale(r,QQ(3)),prodmod(prodmod(r,r,p),r,p)),QQ(1,2))
    return r
def coarse_scalar(x,a):
    t=QQ(1);ans=QQ(0)
    while True:
        ans+=x*t/(x*x+t*t)
        if t<=a:break
        t/=2
    return ans/8
def refine_scalar(x,j):
    for _ in range(j):x=(3*x-x*x*x)/2
    return x

for n,spread,phase,case in product([4,5],[1,10**5],[z(1),z(0,1)],['full','blocks','repeated']):
    if case=='repeated':values=[QQ(0),QQ(1),QQ(1)]+[QQ(spread)]*(n-3)
    else:values=[QQ(0)]+[QQ((i+1)*spread**i)for i in range(1,n)]
    u=eye(n)
    if case=='blocks':u=mul(giv(n,0,1,QQ(1,3),phase),giv(n,2,3,QQ(2,5),phase))
    else:
        for i in range(n-1):u=mm(u,giv(n,i,i+1,QQ(i+1,i+4),phase))
        u=mm(u,giv(n,0,n-1,QQ(1,5),phase))
    M,db=clear(mul(u,diag(values),star(u)))
    W,G,K0,blocks=lanczos(M)
    WB,BB=kgb(M)
    check('branching_exact_sequential_monic_bank',WB==W and BB==blocks)
    J,dj=clear(K0);p=continuant(J)
    check('prefix_continuant_characteristic',conts(J)[-1]==p)
    # Validate all transposed functional cells and actual columns for polynomials.
    for f in [[QQ(1),QQ(2),QQ(-1)],mod([QQ(i+1)for i in range(n)],p),invmod([QQ(1),QQ(1)],p)]:
        ell=functional(f,p,n)
        tv=transpose_cont(transfer_tree(J,0,n),ell)
        check('actual_balanced_continuant_transpose',all(x==dot(v,ell)for x,v in zip(tv,conts(J))))
        actual=evalmat(f,J)
        ds=[]
        for i in range(n):
            colv=col_cont(f,J,i)
            check('actual_fast_transposed_resolvent_column',colv==col(actual,[i]))
            ds.append(dot(pmul(conts(J)[i],conts(revmat(J))[n-i-1]),ell))
        check('actual_all_diagonal_residue_rows',ds==[rr(actual[i][i])for i in range(n)])
    # Actual metric raw Gram, mixed threshold and quota examples.
    f=invmod([QQ(1),QQ(1)],p);F=evalmat(f,J);B=mul(G,F,F);Bint,di=clear(B)
    for threshold in [QQ(0),QQ(1,256*n),QQ(1,4)]:
        g=[rr(G[i][i])*di for i in range(n)]
        sel,L,D=rec_threshold(Bint,g,threshold,quota=n-1,strict=threshold==0)
        check('actual_batch_threshold_same_sequential',sel==direct_threshold(Bint,g,threshold,quota=n-1,strict=threshold==0))

for gap,z0 in product([QQ(1,8),QQ(1,64),QQ(1,1024)],[QQ(1),QQ(2,3),QQ(-1),QQ(-1,2)]):
    z0=z0*gap if abs(z0)<=QQ(2,3) else z0
    if abs(z0)<gap:z0=gap if z0>0 else -gap
    r=coarse_scalar(z0,gap)
    check('coarse_sign_literal_margin',QQ(1,20)<=abs(r)<=QQ(1,2) and r*z0>0)
    for j in range(4):
        rr0=(3*r-r*r*r)/2
        check('cubic_sign_exact_error_recurrence',1-abs(rr0)==(1-abs(r))**2*(3-(1-abs(r)))/2)
        check('cubic_sign_keeps_interval',abs(r)<=abs(rr0)<=1 and rr0*r>0)
        r=rr0
# Low-degree quotient sign refinement against literal matrix and scalar values.
for values,s,c in [([QQ(0),QQ(1),QQ(4)],QQ(1),QQ(1,3)),([QQ(1),QQ(2),QQ(10)],QQ(2),QQ(1,2)),([QQ(0),QQ(1),QQ(1)],QQ(1),QQ(1,3))]:
    J=diag(values);p=continuant(J);r=coarse_poly(p,s,c,QQ(1,64))
    for j in range(4):
        mat=evalmat(refine_poly(r,p,j),J)
        tgt=diag([refine_scalar(coarse_scalar(x/(x+s)-c,QQ(1,64)),j)for x in values])
        check('actual_low_pole_cubic_matrix_refinement',mat==tgt)
        for x in values:check('coarse_filter_literal_eigenvalue',peval(r,x)==coarse_scalar(x/(x+s)-c,QQ(1,64)))
# Fine-group scalar approximation direct algebra guards (known exact spectra).
for eps,n in product([QQ(1,10),QQ(1,100),QQ(1,10000)],[2,4,10,40]):
    delta=eps/10**6;theta=delta/(100*n)
    width=(1+theta)*(1+10*theta)**(n-1)
    check('fine_group_literal_width',width<1+delta/4)
    t=delta/(10**5*n**3);beta=40*n*t
    a=1-beta;b=(1+beta)*width
    check('fine_group_no_jacobi_loewner_slack',b/a<1+delta)
    e=40*n*t
    signedmag=(1+e)*(1+delta/4)
    align=10*n*t
    check('fine_signed_no_jacobi_action_guard',signedmag-1+3*align<QQ(2,5)*delta and e<delta/100)
print(json.dumps({'arithmetic':'exact Gaussian rational, balanced Gram threshold, scalar polynomial and transposed continuant controls','checks':count,'total':sum(count.values())},sort_keys=True,indent=2))
