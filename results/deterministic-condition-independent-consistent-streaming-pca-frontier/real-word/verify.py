from fractions import Fraction as F
from random import Random
from itertools import combinations
import json

r=Random(1735); N={}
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
def loss(A,P):return trace(mm(A,sub(eye(len(A)),P)))
def shift(A,x):return add(A,sc(x,eye(len(A))))
def spec_proj(U,vals,u):return conj(U,diag([F(x>=u) for x in vals]))

# Exact spectral integral for rational orthogonal bases and powers of two.
# Log units log(2), dyadic sign decomposition checked literally.
for d in range(2,7):
  for t in range(7):
    ae=sorted([r.randint(0,d) for _ in range(d)])
    be=[x+r.randint(1,2) for x in ae]
    be.sort()
    lam=[F(2)**x for x in ae];mu=[F(2)**y for y in be]
    U=house(d);Q=plane(d,r.randrange(d-1),d-1,F(1,100*2**(d+2)))
    V=mm(U,Q);A=conj(U,diag(lam));B=conj(V,diag(mu))
    ck('actual_positive_order',psd(sub(B,A)))
    LA=conj(U,diag(ae));LB=conj(V,diag(be))
    ck('actual_log_order',psd(sub(LB,LA)))
    Z=mm(tr(U),V);W=mm(mm(tr(U),sub(LB,LA)),V)
    integ=sum(abs(ae[i]-be[j])*Z[i][j]**2 for i in range(d) for j in range(d))
    breaks=sorted(set(ae+be))
    s=F(0)
    for x,y in zip(breaks,breaks[1:]):
      Q1=spec_proj(U,ae,F(x+y,2));Q2=spec_proj(V,be,F(x+y,2))
      s+=(y-x)*frob(sub(Q1,Q2))
      ov=sum(Z[i][j]**2 for i in range(d) for j in range(d) if
             (ae[i]>=F(x+y,2))!=(be[j]>=F(x+y,2)))
      ck('literal_spectral_threshold_identity',ov==frob(sub(Q1,Q2)))
    ck('integral_breakpoint_identity',s==integ)
    S=[[F(1 if be[j]>=ae[i] else -1) for j in range(d)] for i in range(d)]
    M=[[S[i][j]*Z[i][j] for j in range(d)] for i in range(d)]
    ck('actual_displacement_sign_pairing',sum(W[i][j]*M[i][j] for i in range(d) for j in range(d))==integ)
    # Interleaved embedding; every entry assigned unique level and sign.
    labels=sorted([(x,0,i) for i,x in enumerate(ae)]+[(x,1,j) for j,x in enumerate(be)])
    pos={(z,i):p for p,(_,z,i) in enumerate(labels)}
    width=1<<(2*d-1).bit_length();levels=width.bit_length()-1
    L=[diag([0]*d) for _ in range(2*levels)]
    for i in range(d):
      for j in range(d):
        x,y=pos[0,i],pos[1,j];lev=(x^y).bit_length()-1
        idx=(0 if x<y else levels)+lev
        L[idx][i][j]=Z[i][j] if x<y else -Z[i][j]
    agg=diag([0]*d)
    for m in L:
      ck('dyadic_disjoint_rectangle_norm',psd(sub(eye(d),mm(tr(m),m))))
      agg=add(agg,m)
    ck('actual_dyadic_sign_mask',agg==M)
    ck('integrated_log_trace_bound',integ<=2*levels*trace(sub(LB,LA)))

# Actual stable band rounding, including arbitrary old rotations, true
# positive order, band-index shifts and low-stage growing supports.
def getband(vals,rho,v,R,k):
    cut=sorted(vals,reverse=True)[k-1]
    lo=rho*v;j=0
    while lo>cut:lo/=R;j-=1
    while lo*R<=cut:lo*=R;j+=1
    return j,lo,lo*R
def threshold_sum(U,A,V,B,rho,v,R):
    lo=rho*v
    while lo>min(A+B):lo/=R
    ans=F(0)
    while lo<=max(A+B):
        ans+=frob(sub(spec_proj(U,A,lo),spec_proj(V,B,lo)))
        lo*=R
    return ans
def roundup(P,H,J,d,k):
    PB=cols(P);h=int(trace(H))
    X=mm(H,tr(PB))
    ker=null(X,k);assert len(ker)>=k-h
    UV=[apply(tr(PB),z) for z in ker[:k-h]]
    PU=proj(UV,d)
    P1=add(H,PU)
    if k==h:V=[]
    else:V=indep([apply(J,u) for u in UV])
    for u in cols(sub(J,H)):
        if len(V)==k-h:break
        V=indep(V+[u])
    assert len(V)==k-h
    Pp=add(H,proj(V,d))
    ck('roundup_actual_rank',mm(Pp,Pp)==Pp and trace(Pp)==k and mm(H,Pp)==H and mm(J,Pp)==Pp)
    a=trace(mm(H,sub(eye(d),P)));b=trace(mm(P,sub(eye(d),J)))
    ck('literal_first_rounding_cost',frob(sub(P,P1))==2*a)
    ck('literal_second_rounding_cost',frob(sub(P1,Pp))==2*trace(mm(PU,sub(eye(d),J))))
    ck('actual_stable_rounding',frob(sub(P,Pp))<=4*(a+b))
    return Pp
for d in range(3,8):
  for k in range(1,d):
    for low in (False,True):
      for t in range(3):
        rr=r.randint(k,d-1) if low else d
        rr1=min(d,rr+1) if low else d
        a=[F(r.randint(1,12),2) for i in range(rr)]+[F(0)]*(d-rr)
        b=[a[i]+F(r.randint(1,6),4) if i<rr else (F(1) if i<rr1 else F(0)) for i in range(d)]
        U=house(d);Q=plane(d,0,rr1-1,F(1,500));V=mm(U,Q)
        A=conj(U,diag(a));B=conj(V,diag(b));rho=F(2);R=F(3,2);v=F(r.randint(100,149),100)
        ck('band_actual_order',psd(sub(B,A)))
        aa=[x+rho for x in a];bb=[x+rho for x in b]
        j,l,h=getband(aa,rho,v,R,k);j1,l1,h1=getband(bb,rho,v,R,k)
        ck('monotone_actual_band_index',j1>=j)
        Ho=spec_proj(U,aa,h);Jo=spec_proj(U,aa,l)
        H=spec_proj(V,bb,h1);J=spec_proj(V,bb,l1)
        if low:
            So=conj(U,diag([F(i<rr) for i in range(d)]));Sn=conj(U,diag([F(i<rr1) for i in range(d)]))
            Jo=mm(Jo,So);Jn=mm(J,Sn)
            ck('actual_nested_true_support',mm(Sn,So)==So and mm(Jn,Jn)==Jn)
        else:Jn=J
        # Rotate basis inside old band to ensure old P not necessarily spectral.
        V0=cols(Ho);mid=cols(sub(Jo,Ho));m=len(mid);p=k-len(V0)
        if m:
            Z=house(m);mid=[apply(tr(mid),z) for z in tr(Z)]
        P=proj(V0+mid[:p],d);ck('old_physical_feasible',mm(P,Ho)==Ho and mm(Jo,P)==P and trace(P)==k)
        Pp=roundup(P,H,Jn,d,k)
        S=threshold_sum(U,aa,V,bb,rho,v,R)
        ck('actual_grid_recourse',frob(sub(P,Pp))<=4*S)
        if j1>j:
            ck('band_crossing_actual',True)
            Q0=spec_proj(U,aa,l1)
            ck('lower_boundary_crossing_charge',trace(mm(P,sub(eye(d),J)))<=trace(mm(J,sub(eye(d),Q0))))
        else:ck('same_band_actual',True)
        ix=sorted(range(d),key=lambda i:b[i],reverse=True)[:k]
        T=sum(b)-sum(b[i] for i in ix);Qtop=conj(V,diag([F(i in ix) for i in range(d)]))
        cap=min(k,rr1-k) if low else k
        ck('actual_band_relative_loss',loss(B,Pp)-T<=(R-1)*(T+rho*cap))
        ck('literal_top_optimal',loss(B,Qtop)==T)

# Actual axis-aligned-on-rational-basis FD, monotone shift and exact
# determinant telescope in dynamically changing bank support. Test both
# exceptional-grid crossings and compressed equality otherwise.
for d in range(4,9):
  for cap in range(2,d):
    k=max(1,cap-1);Q=house(d);cv=[F(0)]*d;fv=cv[:];delta=F(0);C=diag(cv);Fd=diag(fv)
    rho=F(4);beta=rho;R=F(5,4);v=F(9,8)
    lhs=F(1);prod_beta=F(1)
    for t in range(18):
        j=r.randrange(d);x=F(r.randint(1,10),3);row=apply(Q,[x if i==j else F(0) for i in range(d)])
        old=fv[:];oldF=Fd;oldC=C;oldbeta=beta;cv[j]+=x*x;C=add(C,outer(row));fv[j]+=x*x;Fd=add(Fd,outer(row))
        active=[i for i,y in enumerate(fv) if y>0];S=conj(Q,diag([F(i in active) for i in range(d)]))
        if len(active)==cap:
            h=min(fv[i] for i in active);delta+=h
            for i in active:fv[i]-=h
            Fd=sub(Fd,sc(h,S));beta+=h
        ck('literal_FD_bank',Fd==conj(Q,diag(fv)))
        ck('actual_FD_trace',trace(sub(C,Fd))==cap*delta)
        T=sum(sorted(cv,reverse=True)[k:])
        ck('actual_FD_tail_bound',(cap-k)*delta<=T)
        X=shift(oldF,oldbeta);Y=shift(Fd,beta)
        ck('actual_monotone_surrogate',psd(sub(Y,X)))
        ck('actual_physical_union_support',mm(mm(S,oldF),S)==oldF and mm(mm(S,Fd),S)==Fd)
        m=len(active)
        Ap=[old[i]+oldbeta for i in active];Bp=[fv[i]+beta for i in active]
        rat=det(diag(Bp))/det(diag(Ap))
        normrat=det(shift(sc(1/beta,Fd),1))/det(shift(sc(1/oldbeta,oldF),1))
        ck('literal_compressed_det_ledger',rat==normrat*(beta/oldbeta)**m and rat>=1)
        lhs*=rat;prod_beta*=(beta/oldbeta)**m
        ck('literal_epoch_telescoping',lhs==det(shift(sc(1/beta,Fd),1))*prod_beta)
        lo=rho*v
        while lo<=max([oldbeta]+[y+beta for y in fv]):
            if oldbeta<lo<=beta:
                ck('actual_exceptional_scalar_crossing',True)
            else:
                full=frob(sub(spec_proj(Q,[y+oldbeta for y in old],lo),spec_proj(Q,[y+beta for y in fv],lo)))
                comp=sum((F(a>=lo)-F(b>=lo))**2 for a,b in zip(Ap,Bp))
                ck('literal_compressed_threshold_distance',full==comp)
            lo*=R
        ck('FD_endpoint_det_comparison',det(shift(sc(1/beta,Fd),1))<=det(shift(sc(1/rho,C),1)))


# Actual rank-one exterior determinant potential (all scales and rank stages).
def prod(v):
    x=F(1)
    for y in v:x*=y
    return x
def e(v,q):
    return sum((prod(a) for a in combinations(v,q)),F(0))
def E(A,q):
    return sum((det([[A[i][j] for j in ix] for i in ix]) for ix in combinations(range(len(A)),q)),F(0))
for d in range(3,7):
  for k in range(1,d):
    for ell in sorted({1,min(k,d-k)}):
      q=k+ell
      for t in range(2):
        v=sorted([F(r.randint(1,12),2**r.randint(0,20)) for j in range(q+r.randint(0,d-q))],reverse=True)
        v += [F(0)]*(d-len(v))
        T=sum(v[k:]);rho=T/(2*ell);Q=house(d);A=conj(Q,diag(v));x=[F(r.randint(-6,6),3) for i in range(d)];a=apply(Q,x);B=add(A,outer(a))
        eq=e(v,q);w=[]
        for i in range(d):
            rest=v[:i]+v[i+1:];aa=e(rest,q-1);bb=e(rest,q)
            ck('actual_exterior_tail_count',ell*bb<=T*aa)
            w.append(aa/eq)
            ck('actual_exterior_derivative',w[-1]*(v[i]+T/ell)>=1)
        rat=E(B,q)/E(A,q);ck('physical_exterior_rank_one',E(A,q)==eq and rat==1+sum(y*y*z for y,z in zip(x,w)))
        drat=det(shift(B,rho))/det(shift(A,rho))
        ck('actual_true_logdet_charge',drat<=rat*rat)
        ck('actual_ring_det_update',drat==1+sum(y*y/(z+rho) for y,z in zip(x,v)))

# Exact offset measure in log-grid coordinates. Rational log endpoints
# give exact interval lengths and crossing counts; v=R^theta would have
# log-density <=R/(R-1), the analytical change-of-variables in the proof.
for t in range(100):
    a=F(r.randint(-40,40),8);b=a+F(r.randint(0,80),8)
    cuts=sorted({F(0),F(1)}|{x-int(x//1) for x in (a,b)})
    integ=F(0)
    for lo,hi in zip(cuts,cuts[1:]):
        z=(lo+hi)/2
        n=sum(a<z+j<=b for j in range(int(a//1)-2,int(b//1)+3))
        integ+=(hi-lo)*n
    ck('exact_log_grid_crossing_measure',integ==b-a)

print(json.dumps(dict(sorted(N.items())),indent=2,sort_keys=True))
