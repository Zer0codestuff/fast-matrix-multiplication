from fractions import Fraction as F
import random,itertools,json,math
from collections import Counter
rng=random.Random(1712)
checks=Counter()
def ck(key,ok):assert ok,key;checks[key]+=1
def normZ(h,a):
 C=Counter()
 for i in range(1,h+1):
  C[2+i]+=1;C[a+i]+=1;C[3]-=1
 return h*(a+h),C # doubled base-two exponent, Gamma arguments doubled
for h in range(3,62):
 for a in range(3,min(h+3,18)):
  for k in range(1,h//2+1):
   t=h-k
   e,C=normZ(t,a+2*k);E,D=normZ(h,a)
   C.subtract(D)
   P=Counter({3:k})
   for j in range(h+1,h+k+1):P[a+j]+=1
   for j in range(h-k+1,h+1):P[2+j]-=1
   for j in range(1,2*k+1):P[a+j]-=1
   ck('normalizer_gamma_cancellation',dict((x,y) for x,y in C.items() if y)==dict((x,y) for x,y in P.items() if y))
   ck('normalizer_power2_cancellation',e-E==-k*(a+k))
   ck('large_gamma_delta',k*(a+k-2)==k*(a+k)-2*k)
   ck('small_gamma_mean',sum(a+j for j in range(1,2*k+1))==k*(2*a+2*k+1))
def chi_moment(n,b):return math.prod(n+2*i for i in range(b))
for v in range(1,30):
 for beta in range(1,8):
  den=math.prod(chi_moment(k,beta) for k in range(2,v+2))
  for l in range(v+1):
   num=math.prod(chi_moment(k,beta) for k in range(l+2,v+2))
   ck('determinant_moment_ratio',F(num,den)<=F(1,math.factorial(l+1)**beta))
   c=math.comb(v,l)
   ck('minkowski_scalar_coefficient_guard',F(c,math.factorial(l+1))<=F(v**l,math.factorial(l)**2))
# Exact Gaussian polynomial integrals for 1x1 and 2x2 Wishart with v+1 rows.
def plus(a,b):
 z=a.copy()
 for e,c in b.items():z[e]=z.get(e,0)+c
 return {e:c for e,c in z.items()if c}
def mul(a,b):
 z={}
 for e,c in a.items():
  for f,d in b.items():
   t=tuple(i+j for i,j in zip(e,f));z[t]=z.get(t,0)+c*d
 return z
def powp(a,n,q):
 z={(0,)*q:F(1)}
 for _ in range(n):z=mul(z,a)
 return z
def moments(e):
 if any(i%2 for i in e):return 0
 return math.prod(math.prod(range(1,i,2)) for i in e)
for v in (1,2):
 d=v+1;N=d*v;zero=(0,)*N
 V=[]
 for i in range(d):
  row=[]
  for j in range(v):
   e=list(zero);e[i*v+j]=1;row.append({tuple(e):F(1)})
  V.append(row)
 X=[[{} for _ in range(v)] for _ in range(v)]
 for i in range(v):
  for j in range(v):
   for k in range(d):X[i][j]=plus(X[i][j],mul(V[k][i],V[k][j]))
 det=X[0][0] if v==1 else plus(mul(X[0][0],X[1][1]),{e:-c for e,c in mul(X[0][1],X[1][0]).items()})
 for beta in (1,2,3):
  den=sum(c*moments(e) for e,c in powp(det,beta,N).items())
  ck('actual_gaussian_det_moment',den==math.prod(chi_moment(k,beta) for k in range(2,v+2)))
  for x in (F(1,4),F(1),F(5,2)):
   if v==1:P=plus(det,{zero:x})
   else:
    P=plus(plus(det,{e:x*c for e,c in plus(X[0][0],X[1][1]).items()}),{zero:x*x})
   num=sum(c*moments(e) for e,c in powp(P,beta,N).items())
   bound=sum(F(v**l,math.factorial(l)**2)*x**l for l in range(v+1))
   ck('actual_shifted_det_moment_bound',num/den<=bound**beta)
def T(a):return list(map(list,zip(*a)))
def M(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in T(b)] for row in a]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def tr(a):return sum(r[i] for i,r in enumerate(a))
def sub(a,I):return [[a[i][j] for j in I]for i in I]
def inv(a):
 n=len(a);b=[list(r)+s for r,s in zip(a,eye(n))]
 for i in range(n):
  j=next((j for j in range(i,n) if b[j][i]),None)
  if j is None:return None
  b[i],b[j]=b[j],b[i];p=b[i][i];b[i]=[x/p for x in b[i]]
  for j in range(n):
   if j!=i:
    p=b[j][i];b[j]=[x-p*y for x,y in zip(b[j],b[i])]
 return [r[n:] for r in b]
def char(A):
 n=len(A);powers=[];B=eye(n);c=[F(1)]
 for k in range(1,n+1):
  B=M(B,A);powers.append(tr(B))
  c.append(-sum(c[k-i]*powers[i-1] for i in range(1,k+1))/k)
 return c[::-1]
def deriv(p):return [i*x for i,x in enumerate(p)][1:]
def normder(p,k):
 for _ in range(k):
  p=[x/(len(p)-1) for x in deriv(p)]
 return p
def addp(p,q):return [a+b for a,b in itertools.zip_longest(p,q,fillvalue=0)]
def shiftp(p,a):return addp(p,[a*x for x in deriv(p)])
def mul1(p,q):
 z=[F(0)]*(len(p)+len(q)-1)
 for i,a in enumerate(p):
  for j,b in enumerate(q):z[i+j]+=a*b
 return z
def ev(p,x):
 y=F(0)
 for a in p[::-1]:y=y*x+a
 return y
def psdstrict(A):
 B=[row[:] for row in A];n=len(B)
 for i in range(n):
  if B[i][i]<=0:return False
  for j in range(i+1,n):
   for k in range(i+1,n):
    if j<=k:
     B[j][k]-=B[j][i]*B[i][k]/B[i][i]
     B[k][j]=B[j][k]
 return True
def shift(A,t):return [[x-(t if i==j else 0)for j,x in enumerate(row)]for i,row in enumerate(A)]
for n in range(3,9):
 for s in range(1,n):
  G=[[F(rng.randrange(-4,5)) for j in range(s)]for i in range(n)]
  Q=inv(M(T(G),G))
  if Q is None:continue
  P=M(G,M(Q,T(G)))
  allp=[F(1)]
  for i in range(s):allp=mul1(allp,[F(-1),F(1)])
  allp=[F(0)]*(n-s)+allp
  ck('full_projector_char',char(P)==allp)
  for d in range(1,s+1):
   r=n-s;m=n-d;ell=s-d;D=min(r,d)
   L=[sub(P,I) for I in itertools.combinations(range(n),d)]
   Cp=[char(A) for A in L];avg=[sum(p[j]for p in Cp)/len(Cp)for j in range(d+1)]
   q=normder(allp,n-d)
   ck('average_principal_characteristic',avg==q)
   phi=F(d*(m+1),ell+1)
   ck('root_reciprocal_trace',-q[1]/q[0]==phi)
   w=[p[0]*(-1)**d for p in Cp]
   ck('volume_weight_sum',sum(w)==math.comb(s,d))
   alpha=1/(4*phi)
   ta=F(1,2)/phi
   if ell:
    ta=max(ta,F(ell*ell,8*s*m+8*r*d))
   # both candidate t are valid using reciprocal trace or safe rationalized root lower.
   ck('transformed_average', [sum(shiftp(p,alpha)[j]for p in Cp)/len(Cp)for j in range(d+1)]==shiftp(q,alpha))
   exists=False
   for A,wj in zip(L,w):
    if wj<=0:continue
    AJ=shift(A,ta)
    if psdstrict(AJ) and tr(inv(AJ))<=4*phi:
     exists=True;break
   ck('actual_joint_shifted_leaf',exists)
   for t in (F(1,16),F(1,2),F(2)):
    terms=[ev(p,-t)*(-1)**d for p in Cp]
    ck('determinant_ratio_with_singular_omission',sum(v for v,wt in zip(terms,w) if wt>0)/sum(w)<=ev(q,-t)/q[0])
   # One deletion level followed by derivatives, then apply shift; exact mixture.
   children=[normder(char(sub(P,[i for i in range(n)if i!=j])),n-d-1) for j in range(n)]
   if n>d:
    ck('derivative_child_mixture',[sum(p[j]for p in children)/n for j in range(d+1)]==q)
print(json.dumps(dict(sorted(checks.items())),indent=2,sort_keys=True))
