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

for n,spread,phase,case in product([4,5],[1,10**8],[z(1),z(0,1)],['full','blocks','repeated']):
    if case=='repeated':values=[QQ(0),QQ(1),QQ(1)]+[QQ(spread)]*(n-3)
    else:values=[QQ(0)]+[QQ((i+1)*spread**i)for i in range(1,n)]
    u=eye(n)
    if case=='blocks':
        u=mul(giv(n,0,1,QQ(1,3),phase),giv(n,2,3,QQ(2,5),phase))
    else:
        for i in range(n-1):u=mm(u,giv(n,i,i+1,QQ(i+1,i+4),phase))
        u=mm(u,giv(n,0,n-1,QQ(1,5),phase))
    M,Db=clear(mul(u,diag(values),star(u)))
    W,G,K0,blocks=lanczos(M)
    J,Dj=clear(K0)
    check('integer_tridiagonal',integral(J))
    vals=[x*Db*Dj for x in values]
    cp=continuant(J)
    check('actual_continuant_characteristic',evalmat(cp,J)==zeros(n,n))
    for x in set(vals):check('literal_known_roots',not peval(cp,x))
    shifts=set(vals+[QQ(-1),max(vals)+1]+[(x+y)/2 for x,y in zip(sorted(vals),sorted(vals)[1:])])
    for t in shifts:
        check('exact_descartes_real_root_count',variation(shift(cp,t))==sum(x>t for x in vals))
    powers=[];powJ=eye(n)
    for k in range(n):
        powers.append([powJ[i][i]for i in range(n)])
        powJ=mm(J,powJ)
    pos=sorted(set(x for x in vals if x>0))
    for s in pos:
        h0=filter_x(cp,s,s/2,2*s,2)
        f=evalmat(h0,J);df=filter_dense(J,s,s/2,2*s,2)
        check('actual_scalar_vs_dense_filter',f==df)
        check('metric_selfadjoint_filter',mm(star(f),G)==mm(G,f))
        h=prodmod(h0,h0,cp);hf=evalmat(h,J)
        check('actual_squared_filter_polynomial',hf==mm(f,f))
        gramraw=mm(G,hf);physical=mm(W,f)
        check('actual_physical_gram',gram(physical)==gramraw)
        diagmom=[sum((z(h[k])*powers[k][i]for k in range(len(h))),z())*G[i][i]for i in range(n)]
        check('actual_moment_table_squared_gram',diagmom==[gramraw[i][i]for i in range(n)])
        B,bd=clear(gramraw)
        g=[rr(G[i][i])for i in range(n)]
        d=QQ(1);ds=[rr(B[i][i])for i in range(n)]
        prior=[];selected=[]
        m=min(sum(x==s for x in vals),sum(x>0 for x in vals))
        for _ in range(m):
            # Compare fraction-free selected pivot with the direct conceptual
            # normalized-column squared residual in the actual physical basis.
            pool=[i for i in range(n)if i not in selected]
            p=max(pool,key=lambda i:(ds[i]/g[i],-i))
            scores=[]
            for i in pool:
                c=col(physical,[i])
                if selected:
                    q=col(physical,selected)
                    c=sub(c,mul(q,inv(gram(q)),star(q),c))
                scores.append(rr(inner(c,c))/g[i])
                check('physical_normalized_greedy_scores',scores[-1]==ds[i]/(d*bd*g[i]))
            check('actual_greedy_pivot_choice',p==max(pool,key=lambda i:(scores[pool.index(i)],-i)))
            newcol=oncol(h,J,p)
            bcol=[rr(G[i][i]*newcol[i][0])*bd for i in range(n)]
            check('actual_horner_requested_gram_column',bcol==[rr(B[i][p])for i in range(n)])
            for pp,dd,cpcol in prior:
                v=cpcol[pp]
                bcol=[(v*x-cpcol[i]*bcol[pp])/dd for i,x in enumerate(bcol)]
            check('actual_fraction_free_schur_diagonal',bcol[p]==ds[p] and bcol[p]>0)
            check('fraction_free_selected_column_integral',all(x.denominator==1 for x in bcol))
            if selected:
                Q=col(B,selected)
                S=[[B[i][j]for j in selected]for i in selected]
                want=sub(col(B,[p]),mul(Q,inv(S),[[B[j][p]]for j in selected]))
            else:want=col(B,[p])
            for i in pool:check('actual_replayed_schur_column',bcol[i]==rr(want[i][0])*d)
            p0=ds[p];prior.append((p,d,bcol))
            ds=[(p0*x-y*y)/d for x,y in zip(ds,bcol)]
            d=p0;selected.append(p)
            check('actual_horner_physical_candidate',mm(W,oncol(h0,J,p))==col(physical,[p]))
            check('fixed_original_minor_determinant',d==rr(det([[B[i][j]for j in selected]for i in selected])))
print(json.dumps({'arithmetic':'exact Gaussian rational and rational polynomial operations','checks':count,'total':sum(count.values())},sort_keys=True,indent=2))
