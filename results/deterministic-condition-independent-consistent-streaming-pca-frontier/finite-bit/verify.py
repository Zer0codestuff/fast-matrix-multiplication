from fractions import Fraction as F
from random import Random
from itertools import combinations
from math import isqrt, comb
import json

r=Random(1754); N={}
def ck(s,c):
    assert c,s
    N[s]=N.get(s,0)+1
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(v):return [[F(v[i]) if i==j else F(0) for j in range(len(v))] for i in range(len(v))]
def tr(A):return [list(x) for x in zip(*A)]
def add(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(x,y)] for x,y in zip(A,B)]
def sc(a,B):return [[a*x for x in v] for v in B]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mm(A,B):return [[dot(a,b) for b in tr(B)] for a in A]
def outer(a,b=None):
    if b is None:b=a
    return [[x*y for y in b] for x in a]
def trace(A):return sum(A[i][i] for i in range(len(A)))
def frob(A):return sum(a*a for v in A for a in v)
def det(A):
    B=[list(map(F,x)) for x in A];p=F(1)
    for i in range(len(B)):
        j=next((j for j in range(i,len(B)) if B[j][i]),None)
        if j is None:return F(0)
        if j!=i:B[i],B[j]=B[j],B[i];p=-p
        z=B[i][i];p*=z
        for j in range(i+1,len(B)):
            t=B[j][i]/z;B[j]=[x-t*y for x,y in zip(B[j],B[i])]
    return p
def inv(A):
    n=len(A);B=[list(map(F,v))+eye(n)[i] for i,v in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if B[j][i]);B[i],B[j]=B[j],B[i];z=B[i][i]
        B[i]=[x/z for x in B[i]]
        for j in range(n):
            if j!=i:
                z=B[j][i];B[j]=[x-z*y for x,y in zip(B[j],B[i])]
    return [v[n:] for v in B]
def rref(A,n=None):
    B=[list(map(F,v)) for v in A];n=len(B[0]) if n is None else n;p=0;inds=[]
    for j in range(n):
        i=next((i for i in range(p,len(B)) if B[i][j]),None)
        if i is None:continue
        B[p],B[i]=B[i],B[p];z=B[p][j];B[p]=[x/z for x in B[p]]
        for i in range(len(B)):
            if i!=p:
                z=B[i][j];B[i]=[x-z*y for x,y in zip(B[i],B[p])]
        p+=1;inds.append(j)
    return B,inds
def indep(vs):
    if not vs:return []
    _,I=rref(tr(vs));return [vs[i] for i in I]
def null(A,n):
    B,I=rref(A,n);vs=[]
    for j in range(n):
        if j in I:continue
        x=[F(0)]*n;x[j]=1
        for i,k in enumerate(I):x[k]=-B[i][j]
        vs.append(x)
    return vs
def apply(A,x):return [dot(v,x) for v in A]
def proj(vs,d):
    vs=indep(vs)
    if not vs:return diag([0]*d)
    Q=tr(vs);return mm(mm(Q,inv(mm(tr(Q),Q))),tr(Q))
def cols(A):return indep(tr(A))
def conj(Q,A):return mm(mm(Q,A),tr(Q))
def psd(A):
    return all(det([[A[i][j] for j in ix] for i in ix])>=0
       for q in range(1,len(A)+1) for ix in combinations(range(len(A)),q))
def house(n):
    v=[F(r.randint(-3,4)) for i in range(n)]
    if not any(v):v[0]=1
    Q=sub(eye(n),sc(F(2,dot(v,v)),outer(v)))
    assert mm(Q,tr(Q))==eye(n)
    return Q
def plane(n,i,j,t):
    Q=eye(n);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    Q[i][i]=Q[j][j]=c;Q[i][j]=-s;Q[j][i]=s
    return Q
def rank(A):return len(rref(A)[1])
def shift(A,x):return add(A,sc(x,eye(len(A))))
def rd(x,p):
    y=x*(2**p);n=y.numerator//y.denominator
    if y-n>F(1,2) or (y-n==F(1,2) and n%2):n+=1
    return F(n,2**p)
def rmat(A,p):return [[rd(x,p) for x in v] for v in A]
def rvec(v,p):return [rd(x,p) for x in v]
def sqrtfloor(x,p):return F(isqrt((x*(2**(2*p))).numerator//(x*(2**(2*p))).denominator),2**p)
def cpmod(A,p,q):
    n=len(A);T=[[int(x)%p for x in v] for v in A];X=eye(n);s=[0]
    for _ in range(q):
      X=[[int(x)%p for x in row] for row in mm(X,T)];s.append(int(trace(X))%p)
    c=[1]
    for j in range(1,q+1):c.append(-sum(c[j-i]*s[i] for i in range(1,j+1))*pow(j,-1,p)%p)
    return c[q]
def prime(x):return x>=2 and all(x%j for j in range(2,isqrt(x)+1))
def reconstruct(A,q):
    n=len(A);h=max([2]+[abs(int(x)) for row in A for x in row]);lim=(2*n*h)**n
    x=0;m=1;p=n+1
    while m<=2*lim:
      while not prime(p):p+=1
      y=cpmod(A,p,q);x+=m*((y-x)*pow(m,-1,p)%p);m*=p;p+=1
    return x if 2*x<=m else x-m
def signvar(cs):
    s=[(a>0)-(a<0) for a in cs if a]
    return sum(a!=b for a,b in zip(s,s[1:]))
def inertia(A):
    B=[list(v) for v in A];ans=[0,0,0]
    while B:
        i=next((i for i in range(len(B)) if B[i][i]),None)
        if i is not None:
            v=B[i][i];ans[0 if v>0 else 1]+=1
            rest=[j for j in range(len(B)) if j!=i]
            B=[[B[j][k]-B[j][i]*B[i][k]/v for k in rest] for j in rest]
        else:
            p=next(((i,j) for i in range(len(B)) for j in range(i+1,len(B)) if B[i][j]),None)
            if p is None:ans[2]+=len(B);break
            i,j=p;b=B[i][j];ans[0]+=1;ans[1]+=1;rest=[k for k in range(len(B)) if k not in p]
            B=[[B[x][y]-(B[x][i]*B[j][y]+B[x][j]*B[i][y])/b for y in rest] for x in rest]
    return ans
# Actual integer cross covariance updates, singular and growing.
for d in range(3,8):
  C=diag([0]*d);I=[];X=[[] for _ in range(d)];G=[];rows=[]
  for t in range(2*d+5):
    if rows and t%3==0:
      a=[F(2*x) for x in rows[r.randrange(len(rows))]]
    elif t%7==0:a=[F(0)]*d
    else:a=[F(r.randint(-4,4)) for _ in range(d)]
    Cnew=add(C,outer(a));oldrank=len(I)
    if I:
      res=[x-y for x,y in zip(a,apply(mm(X,inv(G)),[a[i] for i in I]))]
    else:res=a[:]
    if any(res):
      j=next(j for j in range(d) if res[j]!=0);ck('new_cross_pivot_outside',j not in I)
      if I:oldcol=apply(mm(X,inv(G)),X[j])
      else:oldcol=[F(0)]*d
      ck('old_missing_physical_column',oldcol==[v[j] for v in C] and all(x.denominator==1 for x in oldcol))
      X=[row+[oldcol[i]] for i,row in enumerate(X)];I.append(j)
    X=[[x+a[i]*a[j] for x,j in zip(row,I)] for i,row in enumerate(X)]
    G=[[Cnew[i][j] for j in I] for i in I];C=Cnew;rows.append(a)
    ck('integer_cross_physical_entries',X==[[row[j] for j in I] for row in C])
    ck('actual_rank_growth',rank(C)==len(I) and len(I)-oldrank in (0,1))
    if not I:continue
    ck('exact_integer_cross_reconstruction',mm(mm(X,inv(G)),tr(X))==C)
    S=proj(tr(X),d);ck('literal_exact_support',mm(S,C)==C)
    # exact generalized inertia from cross, modular one coefficient at time
    M=mm(tr(X),X);u=F(r.randint(1,12),2)
    B=sub(M,sc(u,G));BB=sc(u.denominator,B)
    cs=[reconstruct(BB,q) for q in range(len(BB)+1)]
    for q,c in enumerate(cs):
      e=sum((det([[BB[i][j] for j in ix] for i in ix]) for ix in combinations(range(len(BB)),q)),F(0))
      ck('actual_modular_single_coefficient',c==(-1)**q*e)
    ck('literal_Descartes_inertia',signvar(cs)==inertia(B)[0])
    ck('actual_generalized_positive_count',signvar(cs)==inertia(shift(C,-u))[0])
    # shifted inverse oracle compared to direct exact inverse
    rho=F(r.randint(1,12),4);W=inv(add(G,sc(1/rho,M)))
    B1=sub(sc(1/rho,eye(d)),sc(1/rho**2,mm(mm(X,W),tr(X))))
    ck('actual_woodbury',mm(shift(C,rho),B1)==eye(d))
    x=[F(r.randint(-4,4),16) for i in range(d)]
    z=apply(B1,x);zr=rvec(z,22)
    ck('literal_rounded_inverse_action',all(abs(a-b)<=F(1,2**23) for a,b in zip(z,zr)))
# Exact short-grid bank FD with physical dyadic noncommuting row rotations.
H4=sc(F(1,2),[[F(1),F(1),F(1),F(1)],[F(1),-F(1),F(1),-F(1)],[F(1),F(1),-F(1),-F(1)],[F(1),-F(1),-F(1),F(1)]])
for t in range(15):
    w=[F(1,2**20) if t%2==0 else F(1,2),F(2),F(3,2),F(r.randint(2,7),2)]
    Y=mm(mm(H4,diag(w)),H4);K=mm(Y,tr(Y));F0=mm(tr(Y),Y)
    d0=min(w)**2;zeta=F(1,2**14)
    ideal=conj(H4,diag([x*x-d0 for x in w]))
    Qhat=add(H4,[[F(r.randint(-2,2),2**38) for j in range(4)] for i in range(4)])
    Z=mm(tr(Qhat),Y)
    dd=[dot(z,z) for z in Z];j=min(range(4),key=dd.__getitem__)
    delta_hat=rd(min(dd),52)+F(1,2**30)
    ck('actual_upper_shrink_guard',0<=delta_hat-d0<=2*zeta)
    Z1=[]
    if d0<=zeta/400:
      for i,z in enumerate(Z):
        if i!=j:Z1.append(rvec(z,30))
      ck('near_zero_fd_branch',True)
    else:
      for i,z in enumerate(Z):
        if i==j:continue
        weight=sqrtfloor(max(F(0),1-delta_hat/dd[i]),38)
        Z1.append(rvec([weight*x for x in z],30))
      ck('ordinary_fd_branch',True)
    F1=mm(tr(Z1),Z1);E=sub(F1,ideal)
    ck('actual_rounded_fd_error',frob(E)<=zeta*zeta)
    ck('actual_shifted_rounded_monotone',psd(sub(shift(F1,delta_hat+zeta),F0)))
    ck('actual_short_bank_rank',rank(F1)<=3)
# Polynomial sign actions: exact rational normalized eigenvalues and rounded
# recurrence, including actual noncommuting coordinates.
for t in range(6):
    d=4;Q=H4 if t%2 else house(d);v=[F(-1),F(-1,2),F(1,2),F(1)]
    Z=conj(Q,diag(v));W=sub(eye(d),mm(Z,Z));x=[F(r.randint(-4,4),4) for i in range(d)]
    Qn=90;y=x[:];s=[F(0)]*d;c=F(1)
    for j in range(Qn+1):
       c0=rd(c,42)
       s=rvec([a+c0*b for a,b in zip(s,y)],42)
       y=rvec(apply(W,y),42);c*=F(2*j+1,2*(j+1))
    ans=rvec([(a+b)/2 for a,b in zip(x,apply(Z,s))],42)
    true=apply(conj(Q,diag([F(z>0) for z in v])),x)
    ck('actual_rounded_polynomial_step',sum((a-b)**2 for a,b in zip(ans,true))<=F(1,2**42))
    for z in v:
       pol=(1+z*sum(F(comb(2*j,j),4**j)*(1-z*z)**j for j in range(Qn+1)))/2
       ck('scalar_sign_tail_bound',abs(pol-F(z>0))<=(1-z*z)**(Qn+1)/(2*z*z))
# Approximate physical forced/allowed ranges, exact rank target and rounded
# frame encoded as literal rational orthogonal projector inside actual S.
for d in range(4,8):
  for p in range(1,d-1):
    rr=d-1;U=house(d);S=conj(U,diag([F(i<rr) for i in range(d)]))
    h=r.randrange(p+1);j=r.randint(p,rr)
    H0=conj(U,diag([F(i<h) for i in range(d)]));J0=conj(U,diag([F(i<j) for i in range(d)]))
    V=mm(U,plane(d,0,rr-1,F(1,2**26)))
    H1=conj(V,diag([F(i<h) for i in range(d)]));J1=conj(V,diag([F(i<j) for i in range(d)]))
    Po=proj(tr(mm(U,plane(d,0,rr-1,F(1,3))))[:p],d);PB=cols(Po)
    nu=null(mm(H1,tr(PB)),p)
    UB=[apply(tr(PB),z) for z in nu[:p-h]];HB=cols(H1)
    WB=indep([apply(J1,u) for u in UB])
    for u in cols(sub(J1,H1)):
      if len(WB)==p-h:break
      WB=indep(WB+[u])
    frame=rmat(tr(HB+WB),55);frame=mm(S,frame)
    Qp=proj(tr(frame),d)
    ck('literal_rational_support_complement',mm(S,Qp)==Qp and rank(Qp)==p)
    Pout=sub(S,Qp);ck('actual_rank_k_output',rank(Pout)==rr-p and mm(Pout,Pout)==Pout)
    bad=trace(mm(H0,sub(eye(d),Qp)))+trace(mm(Qp,sub(eye(d),J0)))
    a=trace(mm(H0,sub(eye(d),Po)));b=trace(mm(Po,sub(eye(d),J0)))
    ck('approximate_physical_band_defect',bad<=F(1,2**30))
    ck('actual_rounding_stable_cost',frob(sub(Qp,Po))<=32*(a+b)+F(1,2**25))
    ck('literal_complement_recourse',frob(sub(Pout,sub(S,Po)))==frob(sub(Qp,Po)))
print(json.dumps(dict(sorted(N.items())),indent=2,sort_keys=True))
