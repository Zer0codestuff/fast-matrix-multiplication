"""Complete coverage and packing feasibility for equal a-by-c sketches over infinite fields."""
from fractions import Fraction

def decide(m,p,a,c,L,cover=True):
 if min(m,p,a,c,L)<1:raise ValueError((m,p,a,c,L))
 moves=[]
 while True:
  if cover:
   if a>=m:return L*c>=p,'whole rows',moves
   if c>=p:return L*a>=m,'whole columns',moves
   if L*a*c<m*p:return False,'cover insufficient volume',moves
  else:
   if a>m or c>p:return False,'pack oversized leaf',moves
   if L*a*c>m*p:return False,'pack excessive volume',moves
   if L*a<=m or L*c<=p:return True,'disjoint packing',moves
  assert a<m and c<p and La(m,a,L) and La(p,c,L) or not cover and (a==m or c==p)
  if 2*m>L*a:
   m,c=L*a-m,p-c;cover=not cover;moves.append(('row',m,p,a,c,'cover' if cover else 'pack'))
  elif 2*p>L*c:
   p,a=L*c-p,m-a;cover=not cover;moves.append(('col',m,p,a,c,'cover' if cover else 'pack'))
  elif m<2*a or p<2*c:
   assert cover and (m<2*a and 2*p<=L*c or p<2*c and 2*m<=L*a)
   return True,'two-cover',moves
  else:return True,'balanced',moves

def La(q,u,L):return L*u>q
if __name__=='__main__':
 from classify import classify
 from collections import Counter
 import json
 cnt=Counter();N=20
 for m in range(1,N+1):
  for p in range(1,N+1):
   for a in range(1,m+1):
    for c in range(1,p+1):
     for L in range(1,min(9,1+m*p)+1):
      co,x,_=decide(m,p,a,c,L,True);pa,y,_=decide(m,p,a,c,L,False);cnt['cover: '+x]+=1;cnt['pack: '+y]+=1
      if m*p==L*a*c:assert co==pa==classify(m,p,a,c,L)[0],(m,p,a,c,L,co,pa)
      if m>=2*a and p>=2*c:assert co==(L*a*c>=m*p) and pa==(L*a*c<=m*p),(m,p,a,c,L,co,pa)
 print(json.dumps(dict(dimension_bound=N,call_cap=9,cumulative_modes=cnt),indent=2))
