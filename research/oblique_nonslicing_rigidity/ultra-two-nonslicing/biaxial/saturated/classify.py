"""Integer descent for saturated uniform independent product-space sketches."""
from fractions import Fraction

def classify(m,p,a,c,L):
 if min(m,p,a,c,L)<1 or m*p!=L*a*c:raise ValueError((m,p,a,c,L))
 if m<a or p<c:return False,'rank exceeds ambient',[]
 path=[]
 while True:
  if m==a or p==c:return True,'slab',path
  if 2*m>L*a:
   m,c=L*a-m,p-c;path.append(('row',m,p,a,c))
  elif 2*p>L*c:
   p,a=L*c-p,m-a;path.append(('column',m,p,a,c))
  else:
   # L(a/m)(1-a/m) and L(c/p)(1-c/p) are both at least 1.
   return True,'balanced',path
  if m<a or p<c or min(m,p,a,c)<=0:return False,'reflection obstruction',path

def known(L,x,y):
 if L<=2:return x==1 or y==1
 if m:=x if x>=y else y:
  if L==3:return m in {Fraction(3),Fraction(2)}
  if L==4:
   if m==2:return True
   d=2/(m-2);return d.denominator==1 and d>=1
 raise ValueError(L)
if __name__=='__main__':
 import json
 N=30;checks={};ex={}
 for m in range(1,N+1):
  for p in range(1,N+1):
   for a in range(1,m+1):
    for c in range(1,p+1):
     if m*p%(a*c):continue
     L=m*p//(a*c);ok,last,path=classify(m,p,a,c,L);checks[last]=checks.get(last,0)+1
     if L<=4:assert ok==known(L,Fraction(m,a),Fraction(p,c)),(m,p,a,c,L,path)
     if (not ok and last not in ex)or(ok and last=='balanced' and L==5 and path and '5-reflected' not in ex):ex[last if not ok else '5-reflected']=(m,p,a,c,L,path)
 print(json.dumps(dict(dimension_bound=N,checked=checks,examples=ex),indent=2))
