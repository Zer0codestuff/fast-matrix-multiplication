from fractions import Fraction as F
import random,json
from math import ceil
rng=random.Random(310836)
c=dict(repeated_projection=0,rank_one=0,variance_cells=0,score_cells=0,stop_cells=0,precise_power_cells=0)
for m,n in ((2,3),(7,11),(16,19),(31,39)):
 for r in range(1,m+1):
  g=m//r
  Y=[[rng.choice((-1,1)) for _ in range(n)] for _ in range(r)]
  A=[Y[i//g][:] if i<r*g else [0]*n for i in range(m)]
  X=[[F(v)+F(rng.randrange(-2,3),16) for v in row] for row in A]
  Yhat=[[sum(X[i][j] for i in range(k*g,(k+1)*g))/g for j in range(n)] for k in range(r)]
  err=sum((Yhat[i][j]-Y[i][j])**2 for i in range(r) for j in range(n))
  full=sum((X[i][j]-A[i][j])**2 for i in range(m) for j in range(n))
  assert g*err<=full and m<=2*r*g and 2*r*g>0
  c['repeated_projection']+=r*n
 for r in (1,max(1,m//2),m):
  T=set(rng.sample(range(m),r));s=[rng.choice((-1,1)) for _ in range(n)]
  A=[[s[j] if i in T else 0 for j in range(n)] for i in range(m)]
  X=[[F(x)+F(rng.randrange(-1,2),8) for x in row] for row in A]
  pred=[sum(X[i][j] for i in T)/r for j in range(n)]
  err=sum((pred[j]-s[j])**2 for j in range(n))
  assert sum((1 if z>=0 else -1)!=v for z,v in zip(pred,s))<=err
  c['rank_one']+=n
for m,n in ((2,3),(3,7),(8,11)):
 H2=m*n
 for t in (F(1),F(1,2),F(1,4),F(1,8)):
  for k in range(20):
   R=[[F(rng.randrange(-5,6),4) for j in range(n)] for i in range(m)]
   er=[sum(x*x for x in row) for row in R];ec=[sum(R[i][j]**2 for i in range(m)) for j in range(n)]
   U=[];V=[]
   for actual,N,L in ((er,n,U),(ec,m,V)):
    for E in actual:
     mu=E/N
     muhat=max(F(0),mu+F(rng.randrange(-2,3),4)*(mu+t))
     u=2*N*(muhat+t)
     assert E<=u<=3*E+3*N*t
     L.append(u);c['score_cells']+=1
   # For exact checks substitute rational lower bound on the positive base probability.
   C=2;Hup=m+n
   P=[[min(F(1),C*((U[i]+V[j])/(t*t*H2)+1/(t*Hup))) for j in range(n)] for i in range(m)]
   for i in range(m):
    assert sum(R[i][j]**2*(1/P[i][j]-1) for j in range(n))<=t*t*H2/C
   for j in range(n):
    assert sum(R[i][j]**2*(1/P[i][j]-1) for i in range(m))<=t*t*H2/C
   c['variance_cells']+=m*n
for e in (F(1,8),F(1,16),F(1,32)):
 for t in (F(1),F(1,2),F(1,4),F(1,8),F(1,16)):
  if t<=e:continue
  for p in (1,2):
   for H2 in (9,63,121,10000):
    term=t*t*H2/e**p
    assert t*H2<=term
    assert (30*term-3*t*H2)/3>=9*term
    assert 3*(30*term)+3*t*H2<=93*term
    assert F(1,8)+F(1,4)<F(1,2)
    c['stop_cells']+=1
# Exact r cutoff inequality raised to rational p denominator/p numerator.
for a,b in ((1,1),(4,3),(3,2),(5,3),(2,1)):
 for e in (F(1,8),F(1,16),F(1,32)):
  for r in (1,2,4,8,16,32):
   if r**b*(8*e)**a<=1:
    assert r**(2*b)*e**(2*a)<=F(1,64)**a
    c['precise_power_cells']+=1
print(json.dumps(c,sort_keys=True))
