from fractions import Fraction as F
import random,itertools,json,math
from collections import Counter
rng=random.Random(1723)
checks=Counter()
def ck(k,b):assert b,k;checks[k]+=1
def T(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in T(B)]for row in A]
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def sub(A,I):return [[A[i][j] for j in I]for i in I]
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
def deriv(p):return [i*x for i,x in enumerate(p)][1:]
def normder(p,k):
 for _ in range(k):p=[x/(len(p)-1) for x in deriv(p)]
 return p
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
 if lo<=0:return None
 low=math.isqrt(den*den*hi.denominator//hi.numerator)
 high=math.isqrt(den*den*lo.denominator//lo.numerator)+1
 L,H=F(low,den),F(high,den)
 ck('inverse_sqrt_guard',L*L*hi<=1 and H*H*lo>=1)
 return L,H
def risk(p):
 d=len(p)-1;tol=F(1,2**11*d);L=H=F(0);count=0
 while len(p)>1:
  g=gcd(p,deriv(p));w,rem=div(p,g);ck('squarefree_quotient',not rem and len(g)<len(p))
  chain=sturm(w);v0=variation(chain,F(0));v2=variation(chain,F(2))
  ck('all_positive_roots',v0-v2==len(w)-1)
  todo=[(F(0),F(2),v0,v2)]
  while todo:
   a,b,va,vb=todo.pop();c=va-vb
   if not c:continue
   guard=sqrt_bounds(a,b)
   if guard and guard[1]-guard[0]<=tol:
    L+=c*guard[0];H+=c*guard[1];count+=c
    ck('certified_root_interval',c>0 and a>0 and b<=2)
   else:
    t=(a+b)/2;vt=variation(chain,t)
    ck('sturm_exact_split',va>=vt>=vb)
    if va>vt:todo.append((a,t,va,vt))
    if vt>vb:todo.append((t,b,vt,vb))
  p=g
 ck('all_multiplicities',count==d and H-L<=F(1,2**11))
 return L,H
def polyshift(p,t):
 # (-1)^d p(t-x)
 d=len(p)-1
 return [sum(c*math.comb(k,j)*t**(k-j)*(-1)**(d+j) for k,c in enumerate(p) if k>=j)for j in range(d+1)]
def transform(p,a):
 v=deriv(p)
 return [c+(a*v[i] if i<len(v) else 0)for i,c in enumerate(p)]
def q(A,S,d):return normder(char(sub(A,S)),len(S)-d)
def greedy(A,d,projection=False):
 n=len(A);S=list(range(n));p=q(A,S,d);start=risk(p)
 while len(S)>d:
  bank=[]
  kids=[]
  for i in S:
   R=[j for j in S if j!=i];u=q(A,R,d);kids.append(u)
   if not u[0]:ck('singular_child_omitted',True);continue
   w=u[0]/(len(S)*p[0]);ck('nonnegative_weight',w>0)
   bank.append((risk(u),R,u,w))
  ck('child_average',all(sum(v[j] for v in kids)/len(S)==c for j,c in enumerate(p)))
  ck('weights_sum_one',sum(b[3]for b in bank)==1)
  for t in (F(1,7),F(1),F(4)):
   ck('positive_mixture_ratio',sum(w*ev(u,-t)/u[0]for _,_,u,w in bank)<=ev(p,-t)/p[0])
  lo,hi=risk(p)
  ck('certified_fractional_potential',sum(w*v[0]for v,_,_,w in bank)<=hi)
  (v,S,p,w)=min(bank,key=lambda b:b[0][1]);ck('actual_greedy_step',v[1]<=hi+F(1,2**11))
 end=risk(p)
 ck('nuclear_actual_leaf',p==char(sub(A,S)) and p[0]!=0 and end[1]<=start[0]+F(n+1,2**11))
 if projection:
  s=int(tr(A));r=n-s;m=n-d;ell=s-d;phi=F(d*(m+1),ell+1)
  a=1/(4*phi);t=max(F(1,2)/phi,F(ell*ell,8*(s*m+r*d)))
  S=list(range(n));p=q(A,S,d)
  ck('initial_shift_sign',all(v>0 for v in polyshift(transform(p,a),t)))
  while len(S)>d:
   for i in S:
    R=[j for j in S if j!=i];u=q(A,R,d)
    if all(v>0 for v in polyshift(transform(u,a),t)):
     S=R;p=u;break
   else:raise AssertionError('no viable child')
   ck('actual_shift_descent',all(v>0 for v in polyshift(p,t)))
  H=sub(A,S);H0=[[v-(t if i==j else 0)for j,v in enumerate(row)]for i,row in enumerate(H)]
  ck('final_simultaneous_barrier',tr(inv(H0))<4*phi and tr(inv(H))<4*phi)
for n in range(3,8):
 for s in sorted({1,n//2,n-1}):
  G=[[F(rng.randrange(-3,4))for j in range(s)]for i in range(n)]
  z=inv(mul(T(G),G))
  if z is not None:
   A=mul(G,mul(z,T(G)))
   for d in sorted({1,s//2 or 1,s}):greedy(A,d,True)
  A=mul(G,T(G))
  if tr(A):
   A=[[x/(tr(A)+1)for x in row]for row in A]
   if z is not None:
    for d in sorted({1,s}):greedy(A,d)
# Exact repeated roots and actual zero-rank branch choices.
for n in range(3,8):
 s=n//2
 A=[[F(i==j and i<s) for j in range(n)]for i in range(n)]
 greedy(A,s,True)
print(json.dumps(dict(sorted(checks.items())),indent=2,sort_keys=True))
