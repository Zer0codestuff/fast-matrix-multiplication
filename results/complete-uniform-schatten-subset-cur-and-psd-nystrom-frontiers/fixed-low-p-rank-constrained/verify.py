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
   ws+=w;C=newton(H,k-1);Q=add(Q,scale(C,w));p=meanpoly(H,k-1);p=p[:len(P)]+[F(0)]*max(0,len(P)-len(p));P=[a+w*b for a,b in zip(P,p)]
   val=potential(H,k-1,kind);bank.append((val,i,H,w))
  ck('conditional_expected_matrix',Q==parent and ws==1)
  ck('conditional_polynomial',P==pp)
  lo,hi=potential(R,k,kind);ck('conditional_jensen_risk',sum(v[0]*w for v,_,_,w in bank)<=hi)
  val,i,R,w=min(bank,key=lambda t:t[0][1]);ck('actual_greedy_potential_step',val[1]<=hi+F(1,2**11));S.append(i);k-=1
 end=risk(char(R));ck('actual_nuclear_leaf',end[1]<=start[0]+F(n+1,2**11) and R==residual(A,S))
# Aligned block projections with exact rational W and actual rank-r projection error.
for N in range(2,12):
 n=N;J=list(range(N));O=eye(N);top=[[F(1,N)]*N for _ in J]
 for tau in (F(1,7),F(1,100)):
  A=add(top,scale(add(O,scale(top,-1)),tau));K=mul(A,A)
  for q0 in range(1,N+1):
   I=list(range(q0));C=get(A,J,I);gram=mul(T(C),C);z=inv(gram)
   PC=mul(C,mul(z,T(C)));w=[sum(u)for u in PC];ww=sum(x*x for x in w)
   PW=[[a*b/ww for b in w]for a in w]
   ck('actual_projector_range',mul(PC,PW)==PW and mul(PW,PW)==PW and tr(PW)==1)
   cc=sum(sum(u)for u in PC)/N;ck('actual_top_cosine',cc==F(q0)/(q0+tau*tau*(N-q0)))
   ck('aligned_block_equality',mul(PW,top)==mul(PC,top))
   R=mul(add(O,scale(PW,-1)),A);RR=mul(R,T(R));eig=[F(0)]+[tau*tau]*(N-2)+[tau*tau*N/(q0+tau*tau*(N-q0))]
   ck('actual_rank_one_residual_spectrum',ec(RR)==elementary(eig))
   B=mul(add(O,scale(PC,-1)),top);BB=mul(B,T(B));tail=scale(add(O,scale(top,-1)),tau*tau)
   Aminus=add(A,scale(mul(PC,top),-1))
   ck('rank_one_upper_covariance',mul(Aminus,T(Aminus))==add(tail,BB))
   ck('rank_one_output_in_span',mul(PC,mul(PC,top))==mul(PC,top))
# Rational rotated SVD, actual compressed conditional expectation and deterministic rank-r greedy.
for n in range(3,8):
 for r in sorted({1,n//2,n-1}):
  v=[F(rng.randrange(1,9)) for _ in range(n)];v2=sum(x*x for x in v)
  H=[[F(i==j)-2*v[i]*v[j]/v2 for j in range(n)]for i in range(n)]
  vals=[F(n-i,2*n) for i in range(n)]
  A=mul(H,mul([[vals[i] if i==j else F(0)for j in range(n)]for i in range(n)],T(H)))
  Ar=mul(H,mul([[vals[i] if i==j and i<r else F(0)for j in range(n)]for i in range(n)],T(H)))
  V=get(H,list(range(n)),list(range(r)));K=mul(T(A),A);tail=add(A,scale(Ar,-1));tailCov=mul(tail,T(tail))
  for m in sorted({r,min(n-1,r+1)}):
   S=[];B=K;k=m
   init=risk(char(mul(T(V),mul(newton(B,k),V))))
   while k:
    exp0=newton(B,k);e=ec(B);G=zero(n);wtotal=F(0);bank=[]
    for j in range(n):
     if j in S:continue
     R0=residual(K,S+[j])
     w0=B[j][j]*ec(R0)[k-1]/(k*e[k])
     if not w0:continue
     E0=newton(R0,k-1);G=add(G,scale(E0,w0));wtotal+=w0
     risk0=risk(char(mul(T(V),mul(E0,V))))
     bank.append((risk0,j,R0,w0))
    ck('conditional_expected_matrix',G==exp0 and wtotal==1)
    p0=risk(char(mul(T(V),mul(exp0,V))))
    ck('compressed_conditional_jensen',sum(zz[0]*w for zz,j,R0,w in bank)<=p0[1])
    val,j,B,w0=min(bank,key=lambda t:t[0][1]);ck('actual_compressed_greedy',val[1]<=p0[1]+F(1,2**11));S.append(j);k-=1
   end=risk(char(mul(T(V),mul(B,V))))
   ck('final_top_residual_bound',end[1]<=init[0]+F(n+1,2**11))
   J=list(range(n));C=get(A,J,S);PC=mul(C,mul(inv(mul(T(C),C)),T(C)))
   X=mul(PC,Ar);E=add(A,scale(X,-1));ecov=mul(E,T(E));topRes=mul(add(eye(n),scale(PC,-1)),Ar);BB=mul(topRes,T(topRes))
   ck('actual_rank_constrained_covariance',ecov==add(tailCov,BB) and mul(PC,X)==X)
   ck('actual_compressed_spectrum',ec(BB)==ec(mul(T(V),mul(B,V)))+[F(0)]*(n-r))
   actual=risk(char(ecov));left=risk(char(tailCov));right=risk(char(BB))
   ck('actual_fractional_subadditivity',actual[0]<=left[1]+right[1])
for j in range(2,70):
 q=F(j,2);N=math.ceil(2*q);g=F(1,10)/q
 ck('near_relative_nuclear_rank_lower',F(N,1)/q>=(1+(N-1)*g)**2)
 ck('near_relative_frobenius_rank_lower',F(N,1)/q-1>=(N-1)/(3*q))
print(json.dumps(dict(sorted(checks.items())),indent=2,sort_keys=True))
