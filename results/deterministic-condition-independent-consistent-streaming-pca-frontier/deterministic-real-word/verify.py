from fractions import Fraction as F
from random import Random
from itertools import combinations
from math import isqrt
import json

r=Random(1815); N={}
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
def loss(C,P):return trace(mm(C,sub(eye(len(C)),P)))
def topvals(v,k):return sorted(range(len(v)),key=lambda i:v[i],reverse=True)[:k]
def topdiag(v,k):return diag([F(i in topvals(v,k)) for i in range(len(v))])
def tail(v,k):return sum(sorted(v,reverse=True)[k:])
def kth(v,k):return sorted(v,reverse=True)[k-1]
eps=F(1,8)
# Literal diagonal and rotated secular rank-one interlacing / inherited mass.
for d in range(3,8):
  for k in range(1,d):
    for t in range(8):
      v=[F(r.randint(1,30),2**r.randint(0,8)) for i in range(d)]
      v[0]=F(5);v[1]=F(7,2)
      if t%2:
          # (+1,+1) rank-one, old difference 3/2, new gap 5/2.
          a=[F(i<2) for i in range(d)]
          nv=v[:];nv[0]=F(13,2);nv[1]=F(4)
          # block [[6,1],[1,9/2]] has eig 13/2,4, columns (2,1) and (-1,2)
          H=eye(d);H[0][0]=H[1][1]=F(2,5);H[1][0]=F(1,5);H[0][1]=F(-1,5)
          B=add(diag(v),outer(a))
          # weighted rank-one projectors equivalent to exact orthonormal basis
          Vcols=tr(H);inds=topvals(nv,k);Q=proj([Vcols[i] for i in inds],d)
          ck('actual_rational_secular_label',all(apply(B,Vcols[i])==[nv[i]*x for x in Vcols[i]] for i in range(d)))
      else:
          a=[F(0)]*d;j=r.randrange(d);a[j]=F(r.randint(1,4)**(1+t%3))
          nv=[x+y*y for x,y in zip(v,a)];B=add(diag(v),outer(a));Q=topdiag(nv,k)
      P0=topdiag(v,k);oldT=tail(v,k)
      i=topvals(v,k)[0];j=next(j for j in range(d) if j not in topvals(v,k))
      R=plane(d,i,j,F(1,2**16));P=conj(R,P0);C=diag(v)
      ck('old_actual_relative_cost',loss(C,P)<=(1+eps)*oldT)
      c=kth(nv,k);T=tail(nv,k);U=diag([F(x>=c) for x in v])
      ck('literal_rank_one_interlacing',trace(U)>=k-1)
      ck('actual_optimal_new_cost',loss(B,Q)==T)
      overlap=trace(mm(P,sub(eye(d),Q)))
      ck('inherited_actual_overlap',overlap<=min(k,2+7*T/c))
      m=max(T/k,min(c,T))
      ck('tail_adaptive_penalty',m*overlap<=9*T)
      ck('old_high_mass_guard',trace(mm(U,sub(eye(d),P)))<=(1+eps)*T/c)
# Actual diagonal full proximal streaming algorithm, including large and
# tiny ridge leverage and exact nondecreasing-alpha telescopes.
for d in range(4,10):
  for k in range(1,d):
    v=[F(0)]*d;P=topdiag(v,k);oldT=F(0);Dold=F(0);alpha=F(0);stage=None
    telescope=F(0);debit=F(0);rec=F(0)
    for t in range(8*d):
      j=t if t<d else r.randrange(d)
      a=F(2**r.randint(0,10));vold=v[:];v[j]+=a*a;T=tail(v,k)
      if not T:
        P=topdiag(v,k);continue
      rr=sum(x>0 for x in v);ell=k if rr>=2*k else 2**((rr-k).bit_length()-1)
      c=kth(v,k);m=max(T/k,min(c,T));oldalpha=alpha;alpha=max(alpha,eps*m/1000)
      if stage!=ell or not oldT:
        if stage is not None:ck('actual_monotone_defect_telescopes',telescope<=0)
        stage=ell;P=topdiag(v,k);Dold=0;oldT=T;telescope=F(0);continue
      h=a*a/(vold[j]+oldT/ell);p=[P[i][i] for i in range(d)]
      Q=topdiag([x+alpha*y for x,y in zip(v,p)],k);D=loss(diag(v),Q)-T
      rt=frob(sub(Q,P));mold=max(oldT/k,min(kth(vold,k),oldT))
      ck('actual_proximal_relative_accuracy',0<=D<=eps*T)
      ck('actual_proximal_spectral_residual',max([F(0)]+[v[i] for i in range(d) if not Q[i][i]])<=2*m)
      if h<=1:
        ck('small_ridge_actual_row_debit',a*a*(1-p[j])<=4*mold*h)
      else:
        span=[i for i in range(d) if p[i] or i==j]
        ia=sorted(span,key=lambda i:v[i],reverse=True)[:k];W=diag([F(i in ia) for i in range(d)])
        ck('large_ridge_actual_comparator_rank',rank(W)==k and frob(sub(W,P))<=2)
        ck('large_ridge_actual_comparator_loss',loss(diag(v),W)-T<=Dold+min(c,T))
      ck('actual_unified_debit',alpha*rt/2<=Dold-D+5*m*min(F(1),h))
      telescope+=(Dold-D)/alpha;rec+=rt;debit+=2*(5*m*min(F(1),h))/alpha
      P=Q;Dold=D;oldT=T
    if stage is not None:ck('actual_monotone_defect_telescopes',telescope<=0)
    ck('total_debit_recourse',rec<=debit)
# Physical noncommuting proximal objective optimality with rational
# diagonalizer chosen first; B is PSD but does not commute with old P.
for d in range(3,7):
  for k in range(1,d):
    for t in range(5):
      U=house(d);v=sorted([F(r.randint(2,20)) for i in range(d)],reverse=True)
      M=conj(U,diag(v));R=house(d);P=conj(R,diag([F(i<k) for i in range(d)]));alpha=F(1,10)
      B=sub(M,sc(alpha,P));Q=conj(U,diag([F(i<k) for i in range(d)]))
      ck('physical_proximal_psd',psd(B) and mm(Q,M)==mm(M,Q))
      for j in range(3):
        W=conj(house(d),diag([F(i<k) for i in range(d)]))
        ck('literal_proximal_optimality',trace(mm(M,sub(Q,W)))>=0)
        ck('literal_proximal_recourse_8',alpha*frob(sub(Q,P))/2<=loss(B,W)-loss(B,Q)+alpha*frob(sub(W,P))/2)
# Actual FD uniform shrink defect for arbitrary rotation and outside
# active-bank padding, even when rank falls below k.
for d in range(4,9):
  for b in range(2,d):
    for k in range(1,b):
      for t in range(3):
        vals=sorted([F(r.randint(1,6)) for j in range(b)],reverse=True)+[F(0)]*(d-b)
        if t==0:vals=[F(1)]*b+[F(0)]*(d-b)
        de=vals[b-1];w=[max(F(0),x-de) for x in vals]
        U=house(d);B=conj(U,diag(vals));Fd=conj(U,diag(w))
        Db=conj(U,diag([F(i<b) for i in range(d)]));P=conj(house(d),diag([F(i<k) for i in range(d)]))
        ck('actual_uniform_shrink',sub(B,Fd)==sc(de,Db))
        pre=loss(B,P)-tail(vals,k);post=loss(Fd,P)-tail(w,k)
        ck('literal_shrink_defect',post==pre-de*trace(mm(P,sub(eye(d),Db))) and 0<=post<=pre)
# Stage rank-one exterior derivative and min(1,h) exact determinant ratio.
def prod(v):
    x=F(1)
    for y in v:x*=y
    return x
def e(v,q):return sum((prod(a) for a in combinations(v,q)),F(0))
for d in range(3,8):
  for k in range(1,d):
    for ell in sorted({1,min(k,d-k)}):
      v=sorted([F(r.randint(1,16),2**r.randint(0,12)) for i in range(d)],reverse=True)
      T=tail(v,k);q=k+ell;a=[F(r.randint(-4,4),2) for i in range(d)];h=sum(x*x/(y+T/ell) for x,y in zip(a,v))
      B=add(diag(v),outer(a));e1=sum((det([[B[i][j] for j in ix] for i in ix]) for ix in combinations(range(d),q)),F(0))
      ck('actual_exterior_ridge_debit',e1/e(v,q)>=1+h)
print(json.dumps(dict(sorted(N.items())),indent=2,sort_keys=True))
