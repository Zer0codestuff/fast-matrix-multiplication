#!/usr/bin/env python3
"""Exact rational controls for high-p original-column relative reconstruction."""
from fractions import Fraction as F
from collections import Counter
import itertools, math, random, json, hashlib

C=Counter(); digest=hashlib.sha256()
def ck(label, cond, value=None):
    assert cond, (label, value)
    C[label]+=1
    digest.update((label+' '+repr(value)+'\n').encode())
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def zero(n,m): return [[F(0) for _ in range(m)] for _ in range(n)]
def diag(v): return [[F(x) if i==j else F(0) for j in range(len(v))] for i,x in enumerate(v)]
def tr(a): return sum(a[i][i] for i in range(len(a)))
def T(a): return [list(row) for row in zip(*a)]
def plus(a,b): return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def scale(a,s): return [[x*s for x in r] for r in a]
def sub(a,b): return plus(a,scale(b,-1))
def mm(a,b):
    b=T(b)
    return [[sum(x*y for x,y in zip(u,v) if x and y) for v in b] for u in a]
def cut(a,i,j): return [[a[x][y] for y in j] for x in i]
def col(a,j): return cut(a,range(len(a)),j)
def power(a,k):
    x=eye(len(a))
    while k:
        if k&1:x=mm(x,a)
        k//=2
        if k:a=mm(a,a)
    return x
def inv(a):
    n=len(a);b=[list(r)+u for r,u in zip(a,eye(n))]
    for j in range(n):
        i=next(i for i in range(j,n) if b[i][j]);b[i],b[j]=b[j],b[i]
        v=b[j][j];b[j]=[x/v for x in b[j]]
        for k in range(n):
            if k!=j and b[k][j]:
                v=b[k][j];b[k]=[x-v*y for x,y in zip(b[k],b[j])]
    return [r[n:] for r in b]
def psd(a):
    while a:
        n=len(a)
        if any(a[i][i]<0 for i in range(n)):return False
        j=next((i for i in range(n) if a[i][i]>0),None)
        if j is None:return all(x==0 for r in a for x in r)
        rem=[i for i in range(n) if i!=j]
        a=[[a[i][k]-a[i][j]*a[j][k]/a[j][j] for k in rem] for i in rem]
    return True
def char_adj(a):
    n=len(a);b=eye(n);c=[F(1)];adj=[[F(1)] for _ in range(n)]
    for k in range(1,n+1):
        m=mm(a,b);v=-tr(m)/k;c.append(v)
        b=plus(m,diag([v]*n))
        if k<n:
            for i in range(n):adj[i].append(b[i][i])
    ck('char_annihilation',b==zero(n,n),n)
    return c,adj
def deriv(c,k):
    for _ in range(k):
        n=len(c)-1;c=[v*(n-i) for i,v in enumerate(c[:-1])]
    return c
def shiftneg(c,threshold):
    n=len(c)-1
    return [sum(c[i]*math.comb(n-i,j)*threshold**(n-i-j)*(-1)**(n+j)
                for i in range(n-j+1)) for j in range(n+1)]
def above(c,t):
    return min(shiftneg(c,t))>0
def spectral_select(k,lam,r,b,t,seed):
    n=len(k);tail=sum(lam[r:]);sig=tail/(8*n)
    # Symmetric rational approximation within sigma/4, literal positive majorant.
    vv=[F((-1)**(i+seed),n) for i in range(n)]
    pert=scale(mm([[x] for x in vv],[vv]),sig/4)
    major=plus(sub(k,pert),diag([sig]*n))
    ck('rational_majorant',psd(sub(major,k)),(n,seed))
    bound=sum(t*(l+2*sig)/(t+l+2*sig) for l in lam)
    ck('strict_barrier_guard',bound < b*t/2,(n,r,b,bound))
    f=inv(major)
    js=list(range(n));p,_=char_adj(f)
    ck('root_threshold',above(deriv(p,b),1/t),(n,b))
    for kstep in range(b):
        fj=cut(f,js,js);p,children=char_adj(fj);remaining=b-kstep-1
        ck('literal_deletion_sum',[sum(v) for v in zip(*children)]==deriv(p,1),(n,kstep))
        eligible=[i for i,x in enumerate(children) if above(deriv(x,remaining),1/t)]
        ck('eligible_child',bool(eligible),(n,kstep,len(eligible)))
        i=eligible[0];jnew=[j for h,j in enumerate(js) if h!=i]
        exact,_=char_adj(cut(f,jnew,jnew))
        ck('literal_child_coefficients',exact==children[i],(n,kstep,js[i]))
        js=jnew
    I=[i for i in range(n) if i not in js]
    ck('actual_principal_threshold',psd(sub(cut(f,js,js),diag([1/t]*len(js)))),(n,b))
    sm=inv(cut(f,js,js))
    ck('regularized_schur_cap',psd(sub(diag([t]*len(js)),sm)),(n,b))
    return I
def orth(n,seed):
    rd=random.Random(seed);q=eye(n)
    for k in range(2*n):
        i,j=rd.sample(range(n),2);c,s=rd.choice([(F(3,5),F(4,5)),(F(5,13),F(-12,13)),(F(0),F(1))])
        a,b=q[i],q[j];q[i]=[c*x+s*y for x,y in zip(a,b)];q[j]=[-s*x+c*y for x,y in zip(a,b)]
    ck('literal_rational_orthogonality',mm(q,T(q))==eye(n),(n,seed))
    return q
def proj(a,i):
    v=col(a,i);return mm(mm(v,inv(mm(T(v),v))),T(v))
def residual(a,i):
    x=mm(sub(eye(len(a)),proj(a,i)),a);return x,mm(x,T(x))
def pnormcov(a,z):return tr(power(a,z))


for num,den,n,r,b in [(1,1,10,1,4),(1,2,10,1,4),(1,4,10,1,4),(1,8,12,2,8),(3,7,12,2,8)]:
 v=orth(n,100+den);bases=[F(j%3+1,4) for j in range(n-r)]
 tail=[x**den for x in bases];D=diag([x*x for x in tail]);W=diag([x**(2*(num-den)) for x in bases])
 wd=[x**(2*num) for x in bases];S=sum(wd)
 ck('exact_fractional_weight',mm(W,D)==diag(wd),(num,den))
 tstar=32*S/b;M=F(1)
 while M*M<16*(tstar+max(wd)):M*=2
 B0=mm(diag([M]*r+tail),v);J=diag([F(1)]*r+[W[i][i] for i in range(n-r)])
 K=mm(mm(T(B0),J),B0);I=spectral_select(K,[M*M]*r+wd,r,b,tstar,den)
 bc=col(B0,I);g=mm(mm(T(bc),J),bc);E=cut(eye(n),range(n),range(r))
 coeff=mm(inv(g),mm(T(bc),E));y=mm(bc,coeff);Te=cut(y,range(r),range(r))
 coeff=mm(coeff,inv(Te));y=mm(bc,coeff)
 ck('fractional_top_match',cut(y,range(r),range(r))==eye(r),(num,den))
 top=[F(11+j) for j in range(r)];A=mm(diag(top+tail),v);Y=mm(diag([a/M for a in top]+[F(1)]*(n-r)),scale(y,M))
 X=mm(Y,cut(v,range(r),range(n)))
 ck('literal_original_span',X==mm(mm(col(A,I),scale(coeff,M)),cut(v,range(r),range(n))),(num,den))
 cov=mm(sub(A,X),T(sub(A,X)));yy=cut(Y,range(r,n),range(r));G=mm(yy,T(yy))
 ck('literal_fractional_covariance',cov==[[F(0) if i<r or j<r else D[i-r][j-r]+G[i-r][j-r] for j in range(n)] for i in range(n)],(num,den))
 alpha=2*tstar
 ck('fractional_weighted_Gram_order',psd(sub(scale(inv(W),alpha),G)),(num,den))
 ck('exact_uniform_tangent_trace',tr(mm(W,G))<=r*alpha,(num,den,tr(mm(W,G))))
print(json.dumps({'controls':dict(sorted(C.items())),'evidence_sha256':digest.hexdigest()},sort_keys=True,indent=2))
