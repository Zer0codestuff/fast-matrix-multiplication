#!/usr/bin/env python3
"""Exact proof-specific replay, not an actual runtime benchmark."""
from fractions import Fraction as F
import random,json,math
from itertools import product
rng=random.Random(8163019)
stats={k:0 for k in ('systems','projection_digits','projection_rational_checks','good_denominators','wrong_denominators_rejected','integer_lift_steps','signed_center_tests','prefix_controls','exact_stream_numerators','relative_components','stage_tests','accepted_residuals','wide_spread_systems')}
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def solve(A,b):
 n=len(b);E=[[F(x) for x in A[i]]+[F(b[i])] for i in range(n)]
 for k in range(n):
  piv=next((i for i in range(k,n) if E[i][k]),None)
  if piv is None:return None
  E[k],E[piv]=E[piv],E[k];a=E[k][k];E[k]=[x/a for x in E[k]]
  for i in range(n):
   if i!=k and E[i][k]:
    a=E[i][k];E[i]=[x-a*y for x,y in zip(E[i],E[k])]
 return [r[n] for r in E]
def rr(x,M,H):
 a,b=M,x%M;u,v=0,1
 while b>H:
  q,a,b=a//b,b,a%b;u,v=v,u-q*v
 if v<0:b,v=-b,-v
 assert 0<v<=H and abs(b)<=H and math.gcd(b,v)==1 and (b-v*x)%M==0
 return F(b,v)
def params(A,b):
 n=len(b);U=max([1]+[abs(x) for row in A for x in row]+[abs(x) for x in b])
 s=(4*n*U-1).bit_length();R=1<<s;L=6*n+4
 return R,L,s
def lift_proj(A,b,R,L,probes):
 n=len(b);M=R**L;H=R**(3*n+1);r=b[:];P=[0]*n
 qs=[0]*len(probes);c=[0]*len(probes)
 s=(R-1).bit_length()
 for j in range(L):
  y=[x%R for x in r];Ay=mv(A,y);r=[x//R-z for x,z in zip(r,Ay)]
  for i in range(n):P[i]+=R**j*y[i]
  for l,u in enumerate(probes):
   v=c[l]+sum(a*z for a,z in zip(u,y));qs[l]+=(v%R)*R**j;c[l]=v//R
  stats['projection_digits']+=len(probes)
 # Full P is retained here only as an independent validation reference, NOT algorithm storage.
 for l,u in enumerate(probes):assert qs[l]==sum(a*z for a,z in zip(u,P))%M
 return [rr(q,M,H) for q in qs]
def top_ref(x,p):
 if x==0:return (0,0)
 h=max(0,x.bit_length()-p)
 return (x>>h,h)
def top_append(pair,d,k,p):
 # Append a disjoint high digit shifted k bits. No hidden old lower bits.
 v,h=pair
 if not d:return pair
 z=d.bit_length()+k;hh=max(0,z-p)
 if h>=hh:
  old=v<<(h-hh) if v else 0
 else:old=v>>(hh-h)
 if k>=hh:new=d<<(k-hh)
 else:new=d>>(hh-k)
 # The old part is below the new digit; no cross-digit carry.
 return (new+old,hh)
def lift_int(A,b,R,L,D,p):
 n=len(b);s=(R-1).bit_length();C=[0]*n;H=[0]*n;P=[0]*n;Pc=[0]*n
 cf=[0]*n;tp=[(0,0)]*n;tc=[(0,0)]*n;D0=D;Mr=[[R*a+int(i==j) for j,a in enumerate(row)] for i,row in enumerate(A)]
 for j in range(L):
  Dj=D0%R;D0//=R;temp=[C[i]+b[i]*Dj for i in range(n)]
  cj=[x%R for x in temp];C=[x//R for x in temp]
  v=[(cj[i]-H[i])%R for i in range(n)]
  Av=mv(A,v);H=[Av[i]+(H[i]+v[i])//R for i in range(n)]
  for i in range(n):
   z=cf[i]-v[i];w=z%R;cf[i]=z//R
   tp[i]=top_append(tp[i],v[i],j*s,p);tc[i]=top_append(tc[i],w,j*s,p)
   P[i]+=v[i]*R**j;Pc[i]+=w*R**j
   assert Pc[i]==(-P[i])%(R**(j+1))
   assert tp[i]==top_ref(P[i],p) and tc[i]==top_ref(Pc[i],p);stats['prefix_controls']+=2
  # Exact reference check on every stage; algorithm does not form these wide vectors.
  MP=mv(Mr,P);assert H==[x//R**(j+1) for x in MP]
  assert all((x-D*z)%R**(j+1)==0 for x,z in zip(MP,b))
  assert C==[z*(D%(R**(j+1)))//R**(j+1) for z in b]
  stats['integer_lift_steps']+=1
 e=[int(x>=R//2) for x in v];Me=mv(Mr,e);ok=all(H[i]-C[i]==Me[i] for i in range(n))
 w=[P[i]-R**L*e[i] for i in range(n)]
 assert ok==(mv(Mr,w)==[D*x for x in b]);stats['signed_center_tests']+=1
 chosen=[tc[i] if e[i] else tp[i] for i in range(n)]
 return ok,w,e,chosen
def round_int(x): # exact ties-to-even
 q,r=divmod(x.numerator,x.denominator)
 return q+int(2*r>x.denominator or (2*r==x.denominator and (q&1)))
def floorlog(x):
 x=abs(x);assert x>0
 k=x.numerator.bit_length()-x.denominator.bit_length()
 if x<F(2)**k:k-=1
 assert F(2)**k<=x<F(2)**(k+1)
 return k
def short_fraction(x,p):
 if not x:return F(0)
 e=floorlog(x)-p+1;return F(round_int(x/F(2)**e))*F(2)**e
def approximants(D,e,chosen,p):
 dp,ds=top_ref(D,p);out=[]
 for sign,(a,h) in zip(e,chosen):
  x=F(a,dp)*F(2)**(h-ds)*(-1 if sign else 1)
  out.append(short_fraction(x,max(2,p-3)))
 return out
def one_system(A,b):
 n=len(b);R,L,s=params(A,b);Mr=[[R*x+int(i==j) for j,x in enumerate(row)] for i,row in enumerate(A)]
 z=solve(Mr,b);assert z is not None
 D=math.lcm(*(x.denominator for x in z));N=[int(D*x) for x in z]
 t=(8*(2*n*s+1)-1).bit_length();probes=[[rng.randrange(2) for _ in range(n)] for _ in range(t)]
 vals=lift_proj(A,b,R,L,probes)
 for u,v in zip(probes,vals):assert v==sum(x*y for x,y in zip(u,z));stats['projection_rational_checks']+=1
 D0=math.lcm(*(x.denominator for x in vals));assert D%D0==0
 p=rng.choice([9,13,25,60]);good,w,e,tp=lift_int(A,b,R,L,D0,p)
 assert good==(D0==D)
 if good:
  assert w==N;stats['good_denominators']+=1
 else:
  stats['wrong_denominators_rejected']+=1
  good,w,e,tp=lift_int(A,b,R,L,D,p)
  assert good and w==N
 if D>1:
  good0,*_=lift_int(A,b,R,L,1,p);assert not good0;stats['wrong_denominators_rejected']+=1
 stats['exact_stream_numerators']+=n
 hats=approximants(D,e,tp,p)
 for exact,h in zip(z,hats):
  assert (h==0 if exact==0 else abs(h-exact)<=abs(exact)*F(2)**(7-p))
  stats['relative_components']+=1
 stats['systems']+=1
for n in range(1,8):
 for q in range(12):
  A=[[rng.randrange(-5,6) if rng.random()<.6 else 0 for j in range(n)] for i in range(n)]
  b=[rng.randrange(-100,101) for i in range(n)]
  if q==0:b=[0]*n
  if q==1:A=[[0]*n for _ in range(n)]
  one_system(A,b)
# Explicit cancellation and distinct denominator factors; forced probes that miss one factor.
for A,b in [([[1,0],[0,2]],[1,-1]), ([[2,-3,1],[0,0,0],[4,2,-1]],[-3,0,8]), ([[0,0],[1,0]],[-10,1])]:
 one_system(A,b)
# Actual dyadic-input normalized-stage tests, including tiny singular-value cases.
def stage(A,b,h,E,q):
 n=len(b);C=[[round_int(F(2)**h*x) for x in row] for row in A];d=[round_int(F(2)**h*x) for x in b]
 R=1<<(h+(n-1).bit_length()+4);L=6*n+4;s=(R-1).bit_length();p=h+16
 M=[[R*x+int(i==j) for j,x in enumerate(row)] for i,row in enumerate(C)]
 z=solve(M,d);D=math.lcm(*(x.denominator for x in z))
 ok,w,e,tp=lift_int(C,d,R,L,D,p);assert ok
 yt=[R*x for x in approximants(D,e,tp,p)]
 assert all((x==0 if zz==0 else abs(x-R*zz)<=abs(R*zz)*F(2)**(-h-8)) for x,zz in zip(yt,z))
 if any(abs(x)>F(2)**(h+4)*n for x in yt):return None
 yh=[F(round_int(x*2**q),2**q) for x in yt];Y=max(map(abs,yh));T=max(abs(x-v) for x,v in zip(mv(C,yh),d))
 accept=2*n*(F(2)**(-h)*T+F(2)**(-h-1)*(n*Y+1))<=F(2)**(-E)
 stats['stage_tests']+=1
 if accept:
  res=[x-v for x,v in zip(mv(A,yh),b)]
  assert sum(x*x for x in res)<=F(2)**(-2*E)*sum(x*x for x in b)
  stats['accepted_residuals']+=1
  return yh
 return None
for gap in [0,20,90,210,512]:
 for n in (2,3):
  # exact normalized nonzero upper-triangular input, very small last diagonal
  A=[[F(int(i==j),2**(gap if i==n-1 else 0))+(F(rng.randrange(-3,4),8) if i<j else 0) for j in range(n)] for i in range(n)]
  b=[F(1) if i==0 else F(-1,4) for i in range(n)]
  E=12;q=E+(2**16*n**3-1).bit_length();h=max(q,10)
  # upper condition bound via max-entry inverse
  invcols=[solve(A,[int(i==j) for i in range(n)]) for j in range(n)]
  K=n*n*max(abs(x) for row in A for x in row)*max(abs(x) for col in invcols for x in col)
  hcap=max(h, floorlog(F(2)**20*n**4*K*F(2)**E)+1)
  result=None
  while result is None:
   result=stage(A,b,h,E,q)
   if result is None:
    h*=2
    assert h<=2*hcap
  assert h<=2*hcap
  stats['wide_spread_systems']+=1
print(json.dumps(stats,sort_keys=True,separators=(',',':')))
