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

# Actual principal derivative descent on rationally rotated large leading spikes.
for n,r,b,seed in [(10,1,4,4),(12,1,5,7),(14,2,8,2),(11,1,4,9)]:
    v=orth(n,seed);sv=[F(80+j) for j in range(r)]+[F(1+(j%3),8) for j in range(n-r)]
    a=mm(diag(sv),v);lam=[x*x for x in sv];k=mm(T(a),a)
    t=16*sum(lam[r:])/b
    I=spectral_select(k,lam,r,b,t,seed)
    x,R=residual(a,I)
    ck('actual_projection_spectral_cap',psd(sub(diag([t]*n),R)),(n,b))
    kr=mm(T(x),x)
    for z in [2,3,4]:
        S=sum(d**z for d in lam[r:])
        ck('physical_right_left_power',pnormcov(R,z)==pnormcov(kr,z),(n,z))
        ck('cap_plus_tail_bound',pnormcov(R,z)<=S+r*t**z,(n,z))
        selected=I[:];RR=R;xx=x
        for _ in range(min(3,n-b)):
            rz=power(RR,z);old=tr(rz)
            candidates=[]
            for j in range(n):
                if j in selected:continue
                q=col(xx,[j]);norm=mm(T(q),q)[0][0]
                if not norm:continue
                val=mm(mm(T(q),rz),q)[0][0]/norm
                candidates.append((val,j,norm))
            if not candidates:break
            avg=sum(v*w for v,j,w in candidates)/sum(w for v,j,w in candidates)
            ck('weighted_power_removal_identity',avg==tr(mm(rz,RR))/tr(RR),(n,z))
            ck('weighted_power_removal_floor',avg>=old/n,(n,z))
            vv,j,_=max(candidates)
            selected.append(j);xx,RR=residual(a,selected);now=pnormcov(RR,z)
            ck('actual_power_removal',now<=old-vv,(n,z,j))
            ck('actual_geometric_contraction',now<=(1-F(1,n))*old,(n,z,j))

# Exact weighted top interpolation using metric instead of irrational W square root.
# L may be any positive rational with n L^z <= S, beta >= L; tests use exact metric.
for z in [2,3,4,5,7]:
  n,r,b=10,1,4
  v=orth(n,30+z);tail=[F(j%3+1,4) for j in range(n-r)];D=diag([x*x for x in tail])
  S=pnormcov(D,z);L=F(1,32)
  ck('rational_L_guard',n*L**z<=S,z)
  W=plus(power(D,z-1),diag([L**(z-1)]*(n-r)))
  wd=[W[i][i]*D[i][i] for i in range(n-r)]
  tstar=32*sum(wd)/b
  M=F(1)
  while M*M < 16*(tstar+max(wd)):M*=2
  B0=mm(diag([M]*r+tail),v)
  J=diag([F(1)]*r+[W[i][i] for i in range(n-r)])
  K=mm(mm(T(B0),J),B0)
  lam=[M*M]*r+wd
  I=spectral_select(K,lam,r,b,tstar,z)
  bc=col(B0,I);g=mm(mm(T(bc),J),bc)
  E=cut(eye(n),range(n),range(r))
  y=mm(mm(bc,inv(g)),mm(T(bc),E))
  Te=cut(y,range(r),range(r))
  ck('top_projector_lower',psd(sub(Te,diag([1-tstar/(M*M)]*r))),z)
  y=mm(y,inv(Te));ck('exact_top_interpolation',cut(y,range(r),range(r))==eye(r),z)
  actual=mm(diag([F(11)]*r+tail),v)
  # Backtransform top M to actual leading 11, and multiply entire vector by M.
  Y=mm(diag([F(11,1)/M]*r+[F(1)]*(n-r)),scale(y,M))
  X=mm(Y,cut(v,range(r),range(n)))
  # Produce same X as actual selected rational columns times exact small factors.
  coeff=mm(mm(inv(g),mm(T(bc),E)),inv(Te))
  X2=mm(mm(col(actual,I),scale(coeff,M)),cut(v,range(r),range(n)))
  ck('actual_original_span',X==X2,z)
  R=sub(actual,X);cov=mm(R,T(R));Gt=mm(cut(Y,range(r,n),range(r)),T(cut(Y,range(r,n),range(r))))
  ck('literal_physical_covariance',cov==[[F(0) if i<r or j<r else D[i-r][j-r]+Gt[i-r][j-r] for j in range(n)] for i in range(n)],z)
  alpha=2*tstar;beta=alpha/L**(z-1);M0=plus(D,diag([beta]*(n-r)))
  ck('weighted_error_order',psd(sub(scale(inv(W),alpha),Gt)),z)
  ck('beta_guard',beta>=L,z)
  h=math.ceil(F(z-1,2))
  for u in [F(0),F(1,3),F(2,3),F(1)]:
    B=plus(M0,scale(Gt,u));product=eye(n-r);const=F(1)
    for j in range(h):
        term=mm(mm(power(M0,j),Gt),power(inv(M0),j+1))
        ck('weighted_shift_bound',psd(sub(diag([F(4)**j]*(n-r)),mm(T(term),term))),(z,j,u))
        product=mm(product,plus(eye(n-r),scale(term,u)));const*=1+2**j
    ck('literal_graph_norm_telescope',product==mm(power(B,h),power(inv(M0),h)),(z,u))
    ck('weighted_power_bound',psd(sub(scale(W,const**2*(beta/L)**(z-1)),power(B,z-1))),(z,u))
    value=tr(mm(power(plus(D,scale(Gt,u)),z-1),Gt))
    ck('actual_trace_derivative_bound',value<=const**2*alpha*r*(beta/L)**(z-1),(z,u,value))
  ck('actual_high_power_cost',pnormcov(plus(D,Gt),z)<=S+z*const**2*r*beta**z,z)

# Block covariance lower formulas, finite tau, including fully selected blocks.
for N in range(2,9):
  for q in range(1,N+1):
    for tau in [F(1,17),F(1,211)]:
      P=[[F(1,N) for _ in range(N)] for _ in range(N)]
      a=plus(P,scale(sub(eye(N),P),tau));I=list(range(q));Pc=proj(a,I)
      cosine=tr(mm(Pc,P))
      expected=F(q)/(q+tau*tau*(N-q))
      ck('literal_block_cosine',cosine==expected,(N,q,tau))
      _,R=residual(a,I)
      Q=mm(mm(Pc,P),Pc);Pw=scale(Q,1/cosine)
      Rw=mm(mm(sub(eye(N),Pw),mm(a,T(a))),sub(eye(N),Pw))
      for z in [2,3,5]:
        exp=tau*tau*N/(q+tau*tau*(N-q))
        ck('literal_projection_block_power',pnormcov(R,z)==(N-q-1)*tau**(2*z)+exp**z,(N,q,tau,z))
        exp2=tau*tau+(1-tau*tau)*(1-cosine)
        ck('literal_rank_one_block_power',pnormcov(Rw,z)==(N-2)*tau**(2*z)+exp2**z,(N,q,tau,z))
print(json.dumps({'controls':dict(sorted(C.items())),'evidence_sha256':digest.hexdigest()},sort_keys=True,indent=2))
