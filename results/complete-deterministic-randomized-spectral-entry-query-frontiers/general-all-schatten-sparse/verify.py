from fractions import Fraction as F
from math import ceil
import random,json
c=dict(physical_mask_cells=0,mixing_cells=0,schur_cells=0,tail_cells=0,lower_masks=0,actual_lower_entries=0,power_cells=0)
units=[(F(3,5),F(4,5)),(F(5,13),F(-12,13)),(F(1),F(0)),(F(-12,13),F(5,13))]
for M in (2,4,8,16):
 for N in (M,2*M,4*M):
  for d in (1,2,min(3,M)):
   for m,n in ((M,N),(M-1,N),(M,N-1),(M-1,N-1)):
    S=[[F(M,d)*int((j%M-i)%M<d) for j in range(n)] for i in range(m)]
    E=[[1-z for z in row] for row in S]
    for i in range(m):
     for j in range(n):
      assert S[i][j]>=0 and S[i][j]<=F(M,d)
      assert E[i][j]**2<=2+2*F(M,d)*S[i][j]
      c['physical_mask_cells']+=1
    assert sum(z!=0 for row in S for z in row)<=N*d
    for x0 in units:
     for y0 in units:
      # m=1 branch uses the actual unit scalar, otherwise embed two coordinates
      x=list(x0)[:m]+[F(0)]*max(0,m-2); y=list(y0)[:n]+[F(0)]*max(0,n-2)
      if m==1:x=[F(1)]
      if n==1:y=[F(1)]
      assert sum(a*a for a in x)==sum(b*b for b in y)==1
      for L in (F(1,8),F(1,2),F(1),F(2)):
       u=[[abs(a*b) for b in y] for a in x]
       B=[[min(z,L*L/z) if z else F(0) for z in row] for row in u]
       R=[[u[i][j]-B[i][j] for j in range(n)] for i in range(m)]
       f2=sum(B[i][j]**2 for i in range(m) for j in range(n))
       assert f2<=1 and sum(z for row in R for z in row)<=1/L
       weighted=sum(S[i][j]*B[i][j]**2 for i in range(m) for j in range(n))
       g2=sum(E[i][j]**2*B[i][j]**2 for i in range(m) for j in range(n))
       assert g2<=2*f2+2*F(M,d)*weighted
       # Frobenius implies operator mixing bound (conservative for this local fixture).
       EF2=sum(z*z for row in E for z in row)
       mix=weighted-f2
       assert mix*mix<=EF2*sum(B[i][j]**4 for i in range(m) for j in range(n))
       tail=sum((1+S[i][j])*R[i][j] for i in range(m) for j in range(n))
       assert tail==2*sum(sum(row) for row in R)-sum(E[i][j]*R[i][j] for i in range(m) for j in range(n))
       assert tail>=0
       c['mixing_cells']+=1;c['schur_cells']+=1;c['tail_cells']+=1
# Exact actual sparse row transcripts where every selected row really contains probes.
for m,n in ((512,1024),(1024,32768),(4096,65536),(16384,131072)):
 for ee in (8,16,32):
  e=F(1,ee)
  if e*e*m<1:continue
  r=ceil(16*e*e*m);q=m*3
  pairs={(i%n,(3*i+j)%n) for i in range(m) for j in range(3)}
  deg=[0]*m
  for i,j in pairs:deg[i]+=1
  T=set(sorted(range(m),key=lambda i:(deg[i],i))[:r]);h=sum(i in T for i,j in pairs)
  assert len(pairs)==q and h*m<=r*q and h==3*r
  assert (r*n-h)**2>4*e*e*m*n*r*n
  assert r<=17*e*e*m
  c['lower_masks']+=1;c['actual_lower_entries']+=h
# p=a/b exact powers, verify delta and q monomials by clearing denominators.
for a,b in ((1,1),(4,3),(3,2),(5,3),(2,1)):
 for m in (64,256,1024,4096):
  for ee in (8,16,32,64):
   e=F(1,ee)
   if e*e*m<1:continue
   # (delta/c)^a = e^(2b) m^(b-a), hence <=e^(2a)
   da=e**(2*b)*F(m)**(b-a)
   assert da<=e**(2*a)
   # q_scale^a=(m^(2a-2b) e^(-4b)); reciprocal of delta^2
   qa=F(m)**(2*a-2*b)*e**(-4*b)
   assert da*da*qa==1
   # the final p' dual norm interpolation scaling exponent cancels exactly.
   assert da*F(m)**(a-b)*e**(a-2*b)==e**a
   c['power_cells']+=1
assert c['actual_lower_entries']>0
print(json.dumps(c,sort_keys=True))
