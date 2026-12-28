#!/usr/bin/env python3
from fractions import Fraction
import random,json
# Sparse integer Laurent epsilon, polynomial t arithmetic.
def mon(e=0,t=0,c=1):return {(e,t):c} if c else {}
def add(*xs):
 z={}
 for x in xs:
  for k,v in x.items():z[k]=z.get(k,0)+v
 return {k:v for k,v in z.items() if v}
def neg(x):return {k:-v for k,v in x.items()}
def mul(x,y):
 z={}
 for (e,t),a in x.items():
  for (f,u),b in y.items():z[e+f,t+u]=z.get((e+f,t+u),0)+a*b
 return {k:v for k,v in z.items() if v}
def power(x,n):
 z=mon()
 for _ in range(n):z=mul(z,x)
 return z
def td(x):return max((t for e,t in x),default=-1)
def divmodt(x,y):
 # y monic in t, leading coefficient exactly 1
 d=td(y);assert d>=0 and {(e,t):v for (e,t),v in y.items() if t==d}==mon(0,d)
 z={}
 while x and td(x)>=d:
  h=td(x);c={(e,t-d):v for (e,t),v in x.items() if t==h}
  z=add(z,c);x=add(x,neg(mul(c,y)))
 return z,x
def rem(x,y):return divmodt(x,y)[1]
def lim(x):
 assert all(e>=0 for e,t in x)
 return {(0,t):v for (e,t),v in x.items() if e==0}
def ev(x,v):return add(*[mon(0,t,c*v**e) for (e,t),c in x.items()])
def ecoeff(x,j):return {(e,0):v for (e,t),v in x.items() if t==j}
def coords(x,n):return [ecoeff(x,j) for j in range(n)]
def degree(x):return max((e for e,t in x),default=0)
def mm(X,Y):return [[sum(X[i][k]*Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]
def rank(A):
 A=[list(map(Fraction,r)) for r in A];n=len(A);m=len(A[0]);i=0
 for j in range(m):
  c=next((k for k in range(i,n) if A[k][j]),None)
  if c is None:continue
  A[i],A[c]=A[c],A[i];v=A[i][j];A[i]=[x/v for x in A[i]]
  for k in range(i+1,n):
   v=A[k][j]
   if v:A[k]=[a-v*b for a,b in zip(A[k],A[i])]
  i+=1
  if i==n:break
 return i
def evalmat(A,e):return [[ev(x,e).get((0,0),0) for x in r] for r in A]
def eye(n):return [[mon() if i==j else {} for j in range(n)] for i in range(n)]
rng=random.Random(2741127)
stats={"cases":0,"entries":0,"commutators":0,"deviation_entries":0,"max_curve_degree":0,"max_deviation_degree":0}
cases=[(q,d) for q in range(1,6) for d in [0,1,2,q,2*q+1,4*q+q-1] if d>=0]
# dedup while retaining chain-ratio and remainder stress
cases=list(dict.fromkeys(cases))
for q,d in cases:
 p=q+d;s,r=divmod(d,q);n=p+q;k=4
 t0=mon(0,q);eta=mon(3);zeta=mon(3,0,2);rho=mon(3,0,3)
 P=add(t0,neg(eta));Ff=add(power(P,s),neg(zeta)) if s else mon()
 E=add(mon(0,r),neg(rho)) if r else mon()
 Q=mul(Ff,E);M=mul(P,Q)
 lengths=[];remaining=q
 for i in range(min(3,q)):
  if remaining<=0:break
  a=rng.randrange(1,remaining+1);lengths.append(a);remaining-=a
 # occasionally impose exactly three nonzero invariant lengths where possible.
 if q>=3 and (d%2==0):lengths=[1,1,q-2]
 if d==0 and q==1:lengths=[] # zero-module case
 h0=len(lengths);G=eye(3);H=eye(k)
 for mat in (G,H):
  for _ in range(4):
   i,j=rng.sample(range(len(mat)),2);c=mon(0,rng.randrange(q),rng.choice([-2,-1,1,2]))
   mat[i]=[rem(add(x,mul(c,y)),t0) for x,y in zip(mat[i],mat[j])]
 z=[mon(i,sum(lengths[i+1:])) if i<h0 else {} for i in range(3)]
 y=[mon(-i,q-sum(lengths[i:])) if i<h0 else {} for i in range(k)]
 hh=[add(*[mul(a,b) for a,b in zip(Grow,z)]) for Grow in G]
 ff=[add(*[mul(y[i],H[i][j]) for i in range(k)]) for j in range(k)]
 # Explicit original C=G diag H modulo t^q, no Laurent evaluation.
 C=[[rem(add(*[mul(mul(G[i][a],mon(0,q-lengths[a])),H[a][j]) for a in range(h0)]),t0) for j in range(k)] for i in range(3)]
 # Find integer L making discriminant multiplication invertible at eps=1.
 Pe=ev(P,1);Qe=ev(Q,1)
 for lamb in range(2*q+1):
  hh2=[add(hh[0],mon(3,0,lamb)),hh[1],hh[2]]
  de=rem(ev(add(mul(hh2[0],hh2[0]),mul(mon(0,0,4),mul(Q,mul(hh2[1],hh2[2])))),1),Pe)
  cols=[coords(rem(mul(de,mon(0,i)),Pe),q) for i in range(q)]
  if rank([[cols[j][i].get((0,0),0) for j in range(q)] for i in range(q)])==q:
   hh=hh2;break
 else:raise AssertionError("discriminant selection")
 C1=[[rem(mul(hh[i],ff[j]),P) for j in range(k)] for i in range(3)]
 for i in range(3):
  for j in range(k):
   assert lim(C1[i][j])==C[i][j] and degree(C1[i][j])<=12
   stats["deviation_entries"]+=1;stats["max_deviation_degree"]=max(stats["max_deviation_degree"],degree(C1[i][j]))
 # Adapted long basis and literal coordinate conversion.
 LB=[mon(0,i) for i in range(r)]+[mul(E,mul(mon(0,i),power(P,j))) for j in range(s+1) for i in range(q)]
 assert len(LB)==p and all(lim(b)==mon(0,i) for i,b in enumerate(LB))
 def longcoords(x):
  x=rem(x,M)
  if r:high,low=divmodt(x,E);ret=coords(low,r)
  else:high=x;ret=[]
  for j in range(s+1):
   high,low=divmodt(high,P);ret+=coords(low,q)
  assert not high and len(ret)==p
  return ret
 def shortcoords(x):return coords(rem(x,P),q)
 def matrix(cols):return [list(row) for row in zip(*cols)]
 AM=matrix([longcoords(mul(mon(0,1),x))+[{}]*q for x in LB]+
           [[{}]*p+shortcoords(mon(0,j+1)) for j in range(q)])
 mats=[AM]
 for j in range(k):
  coeff=[rng.choice([-2,-1,0,1,2]) for _ in LB]
  aa=add(*[mul(mon(0,0,c),x) for c,x in zip(coeff,LB)])
  ee,bb,cc=[C1[i][j] for i in range(3)]
  dd=add(rem(aa,P),ee)
  cols=[longcoords(mul(aa,x))+shortcoords(mul(cc,x)) for x in LB]
  cols += [longcoords(mul(Q,mul(bb,mon(0,h))))+shortcoords(mul(dd,mon(0,h))) for h in range(q)]
  B=matrix(cols);mats.append(B)
  # Independent epsilon-zero direct modular monomial block action.
  aa0=add(*[mon(0,i,c) for i,c in enumerate(coeff)])
  e0,b0,c0=[C[i][j] for i in range(3)]
  d0=add(rem(aa0,t0),e0);pt=mon(0,p)
  exp=[coords(rem(mul(aa0,mon(0,i)),pt),p)+coords(rem(mul(c0,mon(0,i)),t0),q) for i in range(p)]
  exp += [coords(rem(mul(mon(0,d),mul(b0,mon(0,i))),pt),p)+coords(rem(mul(d0,mon(0,i)),t0),q) for i in range(q)]
  assert [[lim(x) for x in row] for row in B]==matrix(exp)
 for B in mats:
  for row in B:
   for x in row:
    assert all(t==0 and e>=0 for e,t in x) and degree(x)<=21
    stats["entries"]+=1;stats["max_curve_degree"]=max(stats["max_curve_degree"],degree(x))
 for eps in (0,1,2):
  matrices=[evalmat(B,eps) for B in mats]
  for i,A in enumerate(matrices):
   for B in matrices[i+1:]:
    assert mm(A,B)==mm(B,A)
    stats["commutators"]+=1
 stats["cases"]+=1
# Explicit obstruction: p=q=2, all three truncated first-degree
# deviation coordinate vectors, U length=3>2. Scalar R_2 plus
# deviations is a 5-dimensional algebra by direct matrix span/products.
A=[[0,0,0,0],[1,0,0,0],[0,0,0,0],[0,0,1,0]]
D1=[[0]*4 for _ in range(4)];D1[3][2]=1
D2=[[0]*4 for _ in range(4)];D2[1][2]=1
D3=[[0]*4 for _ in range(4)];D3[3][0]=1
I=[[int(i==j) for j in range(4)] for i in range(4)]
Bs=[I,A,D1,D2,D3]
flat=lambda M:[a for row in M for a in row]
assert rank([flat(B) for B in Bs])==5
assert all(mm(X,Y)==mm(Y,X) and rank([flat(B) for B in Bs]+[flat(mm(X,Y))])==5 for X in Bs for Y in Bs)
stats["non_asd_obstruction_dimension"]=5
print(json.dumps(stats,sort_keys=True,indent=2))
