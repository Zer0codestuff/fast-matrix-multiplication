from fractions import Fraction as F
from dataclasses import dataclass
from math import lcm
import random,json
from collections import Counter
r=random.Random(271557)
ct=Counter()
@dataclass(frozen=True)
class G:
    x:F=F(0); y:F=F(0)
    def __init__(self,x=0,y=0):
        object.__setattr__(self,'x',F(x)); object.__setattr__(self,'y',F(y))
    def __add__(a,b):
        if not isinstance(b,G): b=G(b)
        return G(a.x+b.x,a.y+b.y)
    __radd__=__add__
    def __neg__(a): return G(-a.x,-a.y)
    def __sub__(a,b): return a+-b if isinstance(b,G) else a+G(-b)
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        if not isinstance(b,G): b=G(b)
        return G(a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x)
    __rmul__=__mul__
    def __truediv__(a,b):
        if isinstance(b,G): return (a*b.conj())/b.norm2()
        return G(a.x/b,a.y/b)
    def conj(a): return G(a.x,-a.y)
    def norm2(a): return a.x*a.x+a.y*a.y
def ck(name,z):
    assert z,name
    ct[name]+=1
def dot(a,b): return sum((x.conj()*y for x,y in zip(a,b)),G())
def outer(a,b): return [[x*y.conj() for y in b] for x in a]
def eye(n): return [[G(int(i==j)) for j in range(n)] for i in range(n)]
def adj(A): return [list(z) for z in zip(*[[x.conj() for x in row] for row in A])]
def matmul(A,B): return [[sum((x*y for x,y in zip(row,col)),G()) for col in zip(*B)] for row in A]
def mv(A,x): return [sum((a*b for a,b in zip(row,x)),G()) for row in A]
def diagpair(A,B): return sum((A[i][j]*B[j][i] for i in range(len(A)) for j in range(len(B))),G())
def ns(A): return sum(z.norm2() for row in A for z in row)
def vdiff(a,b): return [x-y for x,y in zip(a,b)]

from itertools import product
def zeros(m,n):return [[G() for j in range(n)] for i in range(m)]
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def scale(A,t):return [[t*x for x in a] for a in A]
def block(A,B,C,D):return [a+b for a,b in zip(A,B)]+[a+b for a,b in zip(C,D)]
def gram(A):return matmul(adj(A),A)
def trace(A):return sum((A[i][i] for i in range(len(A))),G())
def diag(d):return [[G(d[i] if i==j else 0) for j in range(len(d))] for i in range(len(d))]
def cols(A,ids):return [[row[i] for i in ids] for row in A]
def get(A,I,J):return [[A[i][j] for j in J] for i in I]
def inv(A):
    n=len(A);B=[a+b for a,b in zip(A,eye(n))]
    for j in range(n):
        p=next(i for i in range(j,n) if B[i][j].norm2())
        B[j],B[p]=B[p],B[j];z=B[j][j];B[j]=[x/z for x in B[j]]
        for i in range(n):
            if i==j:continue
            z=B[i][j]
            if z.norm2():B[i]=[x-z*y for x,y in zip(B[i],B[j])]
    return [row[n:] for row in B]
def triangular(n,beta):
    P=eye(n)
    for i in range(n):
        for j in range(i+1,n):
            P[i][j]=G(F(r.randrange(-4,5),r.randrange(1,6)),F(r.randrange(-4,5),r.randrange(1,6)) if beta==2 else 0)
    return P
def normA(A):return sum(x.norm2() for row in A for x in row)
def congr(P,d):return matmul(matmul(P,diag(d)),adj(P))
def hstack(banks):return [sum((A[i] for A in banks),[]) for i in range(len(banks[0]))]

def rne(a,p):
    if not a:return F(0)
    sg=1 if a>0 else -1;a=abs(a)
    k=a.numerator.bit_length()-a.denominator.bit_length()
    if a<F(2)**k:k-=1
    step=F(2)**(k-p+1);v=a/step;t=v.numerator//v.denominator;frac=v-t
    if frac>F(1,2) or (frac==F(1,2) and t%2):t+=1
    return sg*t*step
def fl(z,p):return G(rne(z.x,p),rne(z.y,p))
def vfl(v,p):return [fl(z,p) for z in v]
def rmv(A,x,p):
    out=[]
    for row in A:
        z=G()
        for a,b in zip(row,x):z=fl(z+fl(a*b,p),p)
        out.append(z)
    return out
def rsolve(R,b,p,lower=False):
    n=len(R);x=[G()]*n
    for i in (range(n) if lower else range(n-1,-1,-1)):
        z=fl(b[i],p)
        for j in (range(i) if lower else range(i+1,n)):z=fl(z-fl(R[i][j]*x[j],p),p)
        x[i]=fl(z/R[i][i],p)
    return x
def plus(a,b):return [x+y for x,y in zip(a,b)]
def vs(a,t):return [x*t for x in a]
def nv(a):return sum(x.norm2() for x in a)
def rndQ(n,m,beta):
    V=eye(n)
    for k in range(3):
        w=[G(r.randrange(-3,4),r.randrange(-3,4) if beta==2 else 0) for i in range(n)]
        h=nv(w)
        if h:V=matmul(V,sub(eye(n),scale(outer(w,w),F(2,h))))
    return cols(V,list(range(m)))

def psd(A):
    B=[row[:] for row in A]
    assert adj(B)==B
    while B:
        p=B[0][0]
        if p.y or p.x<0:return False
        z=[B[i][0] for i in range(1,len(B))]
        if not p.x:
            if any(x.norm2() for x in z):return False
            B=[row[1:] for row in B[1:]]
        else:
            B=sub([row[1:] for row in B[1:]],scale(outer(z,z),1/p.x))
    return True
def le(A,B):return psd(sub(B,A))

def cm(A):return [[G(z) if not isinstance(z,G) else z for z in row] for row in A]
def eq(name,x,y):ck(name,x==y)
def cn(A,s):return psd(sub(scale(eye(len(A[0])),s*s),gram(A)))
def columns(A):return [list(z) for z in zip(*A)]
def sum_mats(Ms,m,n):
    S=zeros(m,n)
    for M in Ms:S=add(S,M)
    return S
def energies(A):return [nv(v) for v in A]
def tree(n,a=0):
    if n==1:return (a,a+1,None,None)
    k=n//2
    return (a,a+n,tree(k,a),tree(n-k,a+k))
def nodes(T):
    a,b,L,R=T
    return [(a,b)]+([] if L is None else nodes(L)+nodes(R))
def leaf_probs(T,estimated,prob=F(1)):
    a,b,L,R=T
    if L is None:return {a:prob}
    l=estimated[(L[0],L[1])];rr=estimated[(R[0],R[1])]
    return leaf_probs(L,estimated,prob*l/(l+rr))|leaf_probs(R,estimated,prob*rr/(l+rr))
from itertools import product
for beta in (1,2):
  for m,n,rk in ((2,3,1),(3,4,2),(4,6,2),(5,5,3)):
    for rep in range(5):
      V=rndQ(n,rk,beta);L=[[G(F(r.randrange(-2,3),5),F(r.randrange(-2,3),5) if beta==2 else 0) for _ in range(rk)] for _ in range(m)]
      A=[[G(F(r.randrange(-4,5),8),F(r.randrange(-4,5),8) if beta==2 else 0) for _ in range(n)] for _ in range(m)]
      B=matmul(L,adj(V));E=sub(A,B);W=F(m*n)+ns(B)
      Rw=[[1+z.norm2() for z in row] for row in B]
      eq('global_weight',W,sum(sum(row) for row in Rw));eq('physical_factor_frob',ns(B),ns(L))
      rowmass=[sum(row) for row in Rw]
      eq('row_weight_table',rowmass,[n+nv(row) for row in L])
      ee=energies(E);cc=energies(adj(E));Et=adj(E);cov=matmul(E,Et)
      ck('unit_bounded_input',all(z.norm2()<=1 for row in A for z in row))
      cell=[[E[i][j].norm2()/(2*W) for j in range(n)] for i in range(m)]
      for i in range(m):
        for j in range(n):
          p=E[i][j].norm2()/(2*Rw[i][j]);ck('thinning_accept',0<=p<=1)
          eq('thinning_physical',Rw[i][j]/W*p,cell[i][j])
      eq('row_marginal',[sum(row) for row in cell],[x/(2*W) for x in ee])
      eq('col_marginal',[sum(z) for z in zip(*cell)],[x/(2*W) for x in cc])
      eq('total_accept',sum(map(sum,cell)),ns(E)/(2*W))
      Xs=[];X2s=[]
      for j in range(n):
        if not cc[j]:continue
        X=scale(outer(columns(E)[j],columns(E)[j]),2*W/cc[j]);prob=cc[j]/(2*W)
        Xs.append(scale(X,prob));X2s.append(scale(matmul(X,X),prob))
        ck('column_raw_psd',psd(X) and psd(sub(scale(eye(m),2*W),X)))
      eq('column_cov_expectation',sum_mats(Xs,m,m),cov)
      eq('column_second_moment',sum_mats(X2s,m,m),scale(cov,2*W))
      Q=rndQ(m,min(rk,m),beta);rr=len(Q[0]);tau=F(10);D=2*W+tau*tau*rr
      lev=energies(Q);eq('leverage_total',sum(lev),rr)
      Ysum=[];YY=[];YtY=[]
      for i in range(m):
        pi=(ee[i]+tau*tau*lev[i])/D
        eq('row_mixture',F(2)*W/D*ee[i]/(2*W)+tau*tau*rr/D*lev[i]/rr,pi)
        if not pi:continue
        Yi=scale(outer([x.conj() for x in Q[i]],[x.conj() for x in E[i]]),1/pi)
        ck('row_raw_amgm',ns(Yi)<=(D/(2*tau))**2)
        Ysum.append(scale(Yi,pi));YY.append(scale(matmul(Yi,adj(Yi)),pi));YtY.append(scale(matmul(adj(Yi),Yi),pi))
      eq('row_cross_expectation',sum_mats(Ysum,rr,n),matmul(adj(Q),E))
      ck('row_variance_left',psd(sub(scale(eye(rr),D),sum_mats(YY,rr,rr))))
      ck('row_variance_right',psd(sub(scale(gram(E),D/(tau*tau)),sum_mats(YtY,n,n))))
      ck('row_variance_absolute',psd(sub(scale(eye(n),D),sum_mats(YtY,n,n))))
      ck('row_total_probability',sum(ee)+tau*tau*rr<=D)
      T=tree(n);nds=nodes(T);eta=F(1,100*(n+1))
      for i in range(m):
        est={}
        for lo,hi in nds:
          true=sum(Rw[i][lo:hi]);est[(lo,hi)]=true*(1+eta*r.choice((-1,0,1)))
        probs=leaf_probs(T,est);eq('tree_proposal_sum',sum(probs.values()),1)
        accept=[]
        for j in range(n):
          true=Rw[i][j]/rowmass[i];p=probs[j];ck('tree_ratio',true/2<=p<=2*true)
          a=true/(2*p);ck('tree_capped_rejection',0<a<=1)
          eq('tree_exact_retained_prob',a*p,true/2);accept.append(a*p)
        eq('tree_half_acceptance',sum(accept),F(1,2))
        for lo,hi in nds:
          v=B[i][lo:hi]
          zz=[]
          for signs in product((-1,1),repeat=len(v)):
            h=[sum((V[j][k].conj()*signs[j-lo] for j in range(lo,hi)),G()) for k in range(rk)]
            val=sum((a*b for a,b in zip(L[i],h)),G())
            eq('literal_implicit_tree_bank',val,sum((x*s for x,s in zip(v,signs)),G()))
            zz.append(val.norm2())
          mu=sum(x.norm2() for x in v)
          eq('sign_tree_mean',sum(zz)/len(zz),mu)
          ck('sign_tree_fourth',sum(x*x for x in zz)/len(zz)<=3*mu*mu)
for beta in (1,2):
 for m,n in ((3,5),(5,7)):
  U=rndQ(m,m,beta);E=matmul(U,cm([[F(1,2**(i+1)) if i==j else 0 for j in range(n)] for i in range(m)]))
  Rset=list(range(m-1));Q=cols(U,Rset);Qp=matmul(Q,adj(Q));C=matmul(cols(E,Rset),adj(cols(E,Rset)))
  eq('physical_span_projection',matmul(Qp,cols(E,Rset)),cols(E,Rset))
  eq('physical_C_supported',matmul(Qp,C),C)
  err=sub(matmul(E,adj(E)),C);tau=F(1,2**m)
  ck('covariance_actual_bound',psd(sub(scale(eye(m),tau*tau),err)))
  Rres=matmul(sub(eye(m),Qp),E)
  eq('physical_residual_covariance',matmul(Rres,adj(Rres)),err)
  T=matmul(adj(Q),E);Ap=matmul(Q,T)
  eq('physical_row_col_correction',sub(E,Ap),Rres)
for beta in (1,2):
 for p in (16,20,24):
  tau=F(1);theta=tau/8;a=tau/256;z=F(2)**(-p);co=(1-z*z)/(1+z*z);sn=2*z/(1+z*z)
  for s1,s2 in ((F(1,2),F(1,4)),(F(1,4),F(1,16)),(F(1,8),F(1,128)),(F(1,8)+z,F(1,8)-z)):
   U=rndQ(4,2,beta);V=rndQ(5,2,beta)
   M=cm([[s1,G(0,s2*sn) if beta==2 else s2*sn],[0,s2*co]])
   A0=matmul(matmul(U,M),adj(V));A=matmul(matmul(U,diag([s1,s2])),adj(V))
   ck('approx_core_to_target',cn(sub(A0,A),tau/64))
   d=[s1*s1,s2*s2];off=sub(gram(M),diag(d))
   ck('literal_diagonal_core_guard',psd(sub(scale(eye(2),a*a),off)) and psd(add(scale(eye(2),a*a),off)))
   ff=[max(0,1-theta/s) for s in (s1,s2)]
   Bc=matmul(M,diag(ff));Bp=matmul(matmul(U,Bc),adj(V))
   rk2=[i for i,f in enumerate(ff) if f]
   eq('actual_shrink_factor',Bp,matmul(matmul(U,cols(Bc,rk2)),adj(cols(V,rk2))) if rk2 else zeros(4,5))
   eq('physical_shrink_gram',gram(Bc),matmul(matmul(diag(ff),gram(M)),diag(ff)))
   ck('physical_shrink_displacement',cn(sub(A0,Bp),theta+a))
   ck('physical_updated_residual',cn(sub(A,Bp),tau/2))
   gd=diag([max(0,s-theta)**2 for s in (s1,s2)])
   ck('actual_shrink_loewner',psd(sub(add(gd,scale(eye(2),a*a)),gram(Bc))))
   for i in rk2:ck('ordered_singular_margin',(max(0,(s1,s2)[i]-theta)+a)<=(s1,s2)[i])
   ck('actual_Frob_monotonicity',ns(Bp)<=ns(A))
for num,den in ((1,1),(4,3),(3,2),(2,1)):
 for K in (1,2,4,8):
  ep=F(2)**(-den*K);R=F(2)**(num*K)
  for n in (R,R*2,R*R):
   ck('proposal_query_cap',ep**-2<=n*R)
   for omnum,omden in ((9,4),(5,2),(3,1)):
    qR=ep**-2*R; dense_n=(n*n)**omden*R**(omnum-2*omden)
    lhs=min(qR**omden,dense_n)
    ck('arith_geomean',lhs*lhs<=qR**omden*dense_n)
    if num==den==1 and omnum<3*omden:ck('nuclear_power_saving',F(omnum+omden,2*omden)<2)
for q in range(1,30):
 for W in (F(1),F(2),F(31,2)):
  tt=F(1,q+1);C=7;ell=11;RR=q*q
  M=C*ell*W/(tt*tt);M=(M.numerator+M.denominator-1)//M.denominator
  ck('round_trial_budget',C*ell*W/(tt*tt)<=M<=2*C*ell*W/(tt*tt))
  ck('stop_lower_mean',M*4*tt*tt*RR/(2*W)<=4*C*ell*RR)
  ck('continue_upper_mean',M*128*tt*tt*RR/(2*W)>=64*C*ell*RR)
print(json.dumps(dict(sorted(ct.items())),indent=2))
