from math import gcd
import json

def solve(p,e):
 m=2*e-1
 HH=[0]*(m+1)
 for z in range(1,m+1):
  x=1
  while x<z:
   HH[z]+=(z+x-1)//x-1
   x*=p
 best=None; bestP=None; endpoint=None
 for r in range(m+1):
  n=(m-r+p-1)//p
  for b in range(3):
   a0=e*HH[r]+2-b*e
   a1=e*HH[n]-2*e+2
   s0=r+1-b
   s1=2*e-r-2+b
   w=(a0-a1)//(s0+s1)
   approx={1,e-1}
   approx.update(min(e-1,max(1,x)) for x in (w,w+1))
   prim={1,e-1}
   for step,k in ((-1,min(e-1,w)),(1,max(1,w+1))):
    while 1<=k<e and gcd(k,e)!=1:k+=step
    if 1<=k<e:prim.add(k)
   def val(j):return max(a0-j*s0 if r else -10**30,a1+j*s1 if n else -10**30)
   for j in approx:
    sc=(val(j),j,r,b)
    if best is None or sc<best:best=sc
   for j in prim:
    sc=(val(j),j,r,b)
    if bestP is None or sc<bestP:bestP=sc
   for j in (1,e-1):
    sc=(val(j),j,r,b)
    if endpoint is None or sc<endpoint:endpoint=sc
 return best,bestP,endpoint

for p in (2,3,5,7,11,13,17):
 rows=[];middle=[]
 for e in range(2,281):
  B,C,E=solve(p,e)
  if B[0]<C[0]:rows.append((e,B,C,E))
  if B[0]<E[0]:middle.append((e,B,C,E))
 print(json.dumps({'p':p,'noncoprime_gap':len(rows),'first_gap':rows[:8],
                   'intermediate_gain':len(middle),'first_intermediate':middle[:6]}),flush=True)
