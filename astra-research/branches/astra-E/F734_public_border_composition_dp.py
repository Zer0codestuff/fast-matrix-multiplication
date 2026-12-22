"""Finite primary seed exercise; separate valid upper compositions from general best rank claims."""
import itertools, json
from functools import lru_cache
from math import prod
# Sources: Strassen; Bini; Alekseev--Smirnov/Smirnov 2013, 2015;
# Conner--Harper--Landsberg; Nazarov--Smirnov 2023; Smirnov exact rectangular.
SEEDS={
(2,2,2):(7,'Strassen'),(2,2,3):(10,'Bini'),(2,2,4):(13,'Alekseev--Smirnov'),
(2,2,5):(16,'Alekseev--Smirnov'),(2,2,6):(19,'Smirnov'),(2,2,7):(22,'Smirnov'),
(2,3,3):(14,'known APA upper; exact border value CHL'),
(2,3,4):(18,'Nazarov--Smirnov 2023'),(2,4,4):(24,'Nazarov--Smirnov 2023'),
(2,4,5):(30,'Nazarov--Smirnov 2023'),
(3,3,3):(20,'Smirnov APA'),(3,3,4):(29,'Smirnov exact'),(3,3,5):(36,'Smirnov exact'),
(3,3,6):(40,'Smirnov exact'),(3,4,4):(38,'Smirnov exact'),(3,4,5):(48,'Smirnov exact'),
(3,4,6):(56,'Smirnov exact 2017'),(3,5,5):(58,'Smirnov exact 2017')}
for nn in range(3,289):SEEDS[tuple(sorted((2,4,nn)))]=min(SEEDS.get(tuple(sorted((2,4,nn))),(float('inf'),'')),(6*nn,'Nazarov--Smirnov 2023 2×n×4'))
@lru_cache(None)
def divs(n):return [i for i in range(1,n+1) if n%i==0]
def key(a):return tuple(sorted(a))
def domain(cap):
 return [(a,b,c) for a in range(1,7) for b in range(a,7) for c in range(b,cap+1)]
def get(x,R):return R[key(x)]
def solve(cap):
 xs=sorted(domain(cap),key=lambda x:(prod(x),x)); H={};R={}
 def install(x,n,parent):
  if n<R.get(x,float('inf')):R[x]=n;H[x]=parent;return 1
  return 0
 for x in xs:install(x,prod(x),('classical',))
 for x,(r,s) in SEEDS.items():
  if x in R:install(x,r,('seed',s))
 for outer in range(20):
  count=0
  for x in xs:
   for i in range(3):
    for j in range(1,x[i]//2+1):
     a=key(x[:i]+(j,)+x[i+1:]);b=key(x[:i]+(x[i]-j,)+x[i+1:])
     count+=install(x,R[a]+R[b],('sum',i,j,a,b))
   for y in itertools.product(*(divs(i) for i in x)):
    z=tuple(a//b for a,b in zip(x,y))
    if min(prod(y),prod(z))==1:continue
    a,b=key(y),key(z)
    count+=install(x,R[a]*R[b],('product',y,z,a,b))
  for x in reversed(xs):
   for j in range(3):
    if x[j]==1:continue
    y=key(x[:j]+(x[j]-1,)+x[j+1:])
    count+=install(y,R[x],('crop',x))
  print('round',outer,count,flush=True)
  if not count:break
 def rec(x,path=frozenset()):
  assert x not in path, x
  t=H[x]
  args=() if t[0] in ('classical','seed') else t[-2:] if t[0] in ('sum','product') else t[-1:]
  return dict(shape=x,rank=R[x],recipe=t,calls=[rec(a,path|{x}) for a in args])
 out={str(x):rec(x) for x in ((2,3,7),(6,6,270),(6,6,288))}
 for x,r in out.items():print(x,r['rank'],r['recipe'])
 json.dump(out,open('F734-public-border-composition-cap288.json','w'),indent=2,sort_keys=True)
if __name__=='__main__':solve(288)
