from fractions import Fraction as F
import random,itertools,json,math
from collections import Counter
rng=random.Random(1742)
checks=Counter()
def ck(k,b):assert b,k;checks[k]+=1
def T(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in T(B)]for row in A]
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def zero(n):return [[F(0)]*n for _ in range(n)]
def add(A,B):return [[x+y for x,y in zip(u,v)]for u,v in zip(A,B)]
def scale(A,b):return [[b*x for x in u]for u in A]
def get(A,I,J):return [[A[i][j]for j in J]for i in I]
def sub(A,I):return get(A,I,I)
def tr(A):return sum(r[i] for i,r in enumerate(A))
def inv(A):
 n=len(A);B=[r[:]+s for r,s in zip(A,eye(n))]
 for i in range(n):
  j=next((j for j in range(i,n) if B[j][i]),None)
  if j is None:return None
  B[i],B[j]=B[j],B[i];v=B[i][i];B[i]=[x/v for x in B[i]]
  for j in range(n):
   if j!=i:
    v=B[j][i];B[j]=[x-v*y for x,y in zip(B[j],B[i])]
 return [r[n:] for r in B]
def char(A):
 n=len(A);B=eye(n);p=[F(1)];ts=[]
 for k in range(1,n+1):
  B=mul(B,A);ts.append(tr(B));p.append(-sum(p[k-i]*ts[i-1] for i in range(1,k+1))/k)
 return p[::-1]
def ec(A):
 p=char(A);return [(-1)**i*p[-1-i] for i in range(len(p))]
def elementary(a):
 e=[F(1)]
 for x in a:
  e.append(F(0))
  for j in range(len(e)-1,0,-1):e[j]+=x*e[j-1]
 return e
def residual(A,I):
 n=len(A)
 if not I:return A
 J=list(range(n));K=sub(A,I);z=inv(K)
 if z is None:return None
 return add(A,scale(mul(get(A,J,I),mul(z,get(A,I,J))),-1))
def newton(A,m):
 e=ec(A);n=len(A)
 if m==0:return A
 if not e[m]:return None
 G=zero(n);B=eye(n)
 for j in range(m):
  G=add(G,scale(B,(-1)**j*e[m-1-j]));B=mul(B,A)
 return add(A,scale(mul(A,mul(G,A)),-1/e[m]))
def meanpoly(A,m):
 e=ec(A);assert e[m]>0
 return [F(math.comb(m+j,m))*e[m+j]/e[m]for j in range(len(A)-m+1)]
# Polynomial routines copied from the independently reproduced constructive proof, adapted for sqrt instead of inverse sqrt.
def deriv(p):return [i*x for i,x in enumerate(p)][1:]
def ev(p,x):
 y=F(0)
 for c in p[::-1]:y=y*x+c
 return y
def trim(p):
 while p and not p[-1]:p.pop()
 return p
def div(a,b):
 a=trim(a[:]);q=[F(0)]*max(0,len(a)-len(b)+1)
 while len(a)>=len(b):
  j=len(a)-len(b);v=a[-1]/b[-1];q[j]+=v
  for i,s in enumerate(b):a[i+j]-=v*s
  a=trim(a)
 return trim(q),a
def gcd(a,b):
 while b:a,b=b,div(a,b)[1]
 return [x/a[-1] for x in a] if a else []
def sturm(p):
 chain=[p,deriv(p)]
 while chain[-1]:
  rem=div(chain[-2],chain[-1])[1]
  if not rem:break
  scale=abs(rem[-1]);chain.append([-x/scale for x in rem])
 return chain
def variation(chain,x):
 signs=[1 if f>0 else -1 for p in chain if (f:=ev(p,x))]
 return sum(a!=b for a,b in zip(signs,signs[1:]))
den=2**24
def sqrt_bounds(lo,hi):
 low=math.isqrt(den*den*lo.numerator//lo.denominator)
 high=math.isqrt(den*den*hi.numerator//hi.denominator)+1
 L,H=F(low,den),F(high,den);ck('sqrt_value_enclosure',L*L<=lo and H*H>=hi)
 return L,H
def risk(p):
 d0=len(p)-1
 while len(p)>1 and not p[0]:p=p[1:]
 d=len(p)-1
 if not d:return F(0),F(0)
 ck('zero_label_count',d<=d0)
 tol=F(1,2**11*d);L=H=F(0);count=0
 while len(p)>1:
  g=gcd(p,deriv(p));w,rem=div(p,g);ck('squarefree_factor',not rem and len(g)<len(p))
  chain=sturm(w);v0=variation(chain,F(0));v2=variation(chain,F(2))
  ck('positive_roots',v0-v2==len(w)-1)
  todo=[(F(0),F(2),v0,v2)]
  while todo:
   a,b,va,vb=todo.pop();c=va-vb
   if not c:continue
   lo,hi=sqrt_bounds(a,b)
   if hi-lo<=tol:L+=c*lo;H+=c*hi;count+=c
   else:
    t=(a+b)/2;vt=variation(chain,t)
    ck('sturm_exact_split',va>=vt>=vb)
    if va>vt:todo.append((a,t,va,vt))
    if vt>vb:todo.append((t,b,vt,vb))
  p=g
 ck('root_multiplicity',count==d and H-L<=F(1,2**11))
 return L,H
def polynomial_risk(L):return risk([(-1)**i*a for i,a in enumerate(L)][::-1])
def select(A,m,kind):
 n=len(A);S=[];k=m;R=A
 def potential(B,t,mode):
  return risk(char(newton(B,t))) if mode=='matrix' else polynomial_risk(meanpoly(B,t))
 start=potential(R,k,kind)
 while k:
  parent=newton(R,k);pp=meanpoly(R,k);bank=[];Q=zero(n);P=[F(0)]*len(pp);ws=F(0);e=ec(R)
  for i in range(n):
   if i in S or not R[i][i]:continue
   H=residual(A,S+[i]);w=R[i][i]*ec(H)[k-1]/(k*e[k])
   if not w:continue
   ws+=w;C=newton(H,k-1);Q=add(Q,scale(C,w));p=meanpoly(H,k-1);ck('conditional_zero_pad',not any(p[len(P):]));p=p[:len(P)]+[F(0)]*max(0,len(P)-len(p));P=[a+w*b for a,b in zip(P,p)]
   val=potential(H,k-1,kind);bank.append((val,i,H,w))
  ck('conditional_expected_matrix',Q==parent and ws==1)
  ck('conditional_polynomial',P==pp)
  lo,hi=potential(R,k,kind);ck('conditional_jensen_risk',sum(v[0]*w for v,_,_,w in bank)<=hi)
  val,i,R,w=min(bank,key=lambda t:t[0][1]);ck('actual_greedy_potential_step',val[1]<=hi+F(1,2**11));S.append(i);k-=1
 end=risk(char(R));ck('actual_nuclear_leaf',end[1]<=start[0]+F(n+1,2**11) and R==residual(A,S))
# Finite principal volume example including deliberate singular principal minors.
for n in range(3,8):
 for r in sorted({2,n-1,n}):
  if r>n:continue
  X=[[F(rng.randrange(-3,4)) for i in range(n)]for _ in range(r)]
  if r<n:X=[u[:-1]+[F(0)]for u in X]
  K=mul(T(X),X);K=scale(K,1/(1+tr(K)));e=ec(K)
  for m in sorted({1,max(1,r//2),r-1}):
   if m>=n or not e[m]:continue
   P=zero(n);ep=[F(0)]*(n+1);ss=F(0)
   for I in itertools.combinations(range(n),m):
    w=ec(sub(K,I))[-1]
    if not w:
     ck('singular_psd_omission',residual(K,list(I))is None);continue
    R=residual(K,list(I));ss+=w;P=add(P,scale(R,w));ep=[a+w*b for a,b in zip(ep,ec(R))]
   ck('positive_volume_normalizer',ss==e[m])
   ck('exact_expected_matrix',scale(P,1/ss)==newton(K,m))
   ck('exact_full_gen_polynomial',[a/ss for a in ep]==meanpoly(K,m)+[F(0)]*m)
   if n<=6:
    select(K,m,'matrix');select(K,m,'polynomial')
# Tail probability algebra, all inputs exact even for a fractional power.
for znum,zden in [(1,2),(1,3),(2,3),(1,1)]:
 for n in range(3,12):
  for _ in range(15):
   x=[F(rng.randrange(0,20),rng.randrange(1,8))for i in range(n)]
   a=[t**zden for t in x];a0=[t**znum for t in x];e=elementary(a);S=sum(a0)
   for ell in range(1,n):
    if not e[ell+1]:continue
    R=e[ell+1]/e[ell];P=[u*elementary(a[:i]+a[i+1:])[ell-1]/e[ell]for i,u in enumerate(a)]
    ck('exact_tail_probabilities',sum(P)==ell and all(0<=v<=1 for v in P))
    for x0,p0 in zip(a,P):ck('newton_pointwise_cap',p0*R<=x0)
    L=sum(x0*p0 for x0,p0 in zip(a0,P))
    ck('holder_power_balance',(ell**zden)*R**znum<=S**znum*L**(zden-znum))
    ck('tail_mass_chebyshev',L*n>=ell*S)
    for i,j in itertools.combinations(range(n),2):ck('co_monotone_inclusion',(a[i]-a[j])*(P[i]-P[j])>=0)
# Actual leading monotonicity and limit against a tail exact formula.
for n in range(3,10):
 for r in range(1,n-1):
  a=[F(rng.randrange(1,30),rng.randrange(1,7))for _ in range(n-r)]
  for ell in range(1,len(a)):
   m=r+ell;ee=elementary(a);R=ee[ell+1]/ee[ell]
   lim=[R]*r+[v*elementary(a[:j]+a[j+1:])[ell]/ee[ell]for j,v in enumerate(a)]
   last=None
   for H in (F(1),F(5),F(100),F(10**8)):
    x=[H]*r+a;ee0=elementary(x)
    b=[v*elementary(x[:j]+x[j+1:])[m]/ee0[m]for j,v in enumerate(x)]
    ck('leading_infinite_bound',all(v<=w for v,w in zip(b,lim)))
    if last:ck('leading_coordinate_monotone',all(v>=w for v,w in zip(b,last)))
    last=b
# Actual block Gram and Schur eigenvalues, rational A and finite tau.
for N in range(2,11):
 for t in (F(1,7),F(1,100)):
  W=[[F(1,N)]*N for _ in range(N)]
  A=add(W,scale(add(eye(N),scale(W,-1)),t))
  K=mul(A,A)
  for q in range(1,N+1):
   H=residual(K,list(range(q)));d=N-q;rs=[F(0)]*q
   if d:rs +=[t*t]*(d-1)+[t*t*N/(q+t*t*d)]
   ck('literal_lower_block_spectrum',ec(H)==elementary(rs))
# Exact near-relative exponent lower guards for p=1 (z=.5) and p=2, all q rational.
for i in range(2,70):
 q=F(i,2)
 N=math.ceil(16*q**3);lo=F(1,10)/q**2
 ck('nuclear_near_relative_guard',(q+(N-1)*lo)**2<=F(N,1)/q)
 N=math.ceil(4*q*q);lo=F(1,3)/q
 ck('frobenius_near_relative_guard',F(N,1)/q-q>=(N-1)*lo)
# Coefficientwise general factor and all-shape tail ratio controls.
for n in range(3,12):
 for r in range(1,n-1):
  x=sorted([F(rng.randrange(1,22))for _ in range(n)],reverse=True);a=x[r:];e=elementary(x);ea=elementary(a)
  for m in range(r,n):
   ell=m-r;d=n-m;c=F(m+1,ell+1)
   for j in range(d+1):
    ck('coefficient_tail_counting',math.comb(m+j,m)*e[m+j]/e[m]<=c**j*ea[j])
   if d<F(len(a),2):
    h=ell//2;u=elementary(a[h:]);k=ell-h
    ck('finite_dimension_ratio_bound',e[m+1]/e[m]<=u[k+1]/u[k]<=F(d,k+1)*max(a[h:]))
print(json.dumps(dict(sorted(checks.items())),indent=2,sort_keys=True))
