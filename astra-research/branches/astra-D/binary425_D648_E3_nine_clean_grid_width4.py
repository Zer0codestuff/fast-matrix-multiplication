from itertools import permutations
from collections import Counter
T=list(permutations((1,2,3),2));assert len(T)==6
def dy(a,b):return sum(b<<(5*i) for i in range(4) if (a>>i)&1)
def rank(V):
 D={}
 for x in V:
  while x:
   k=x.bit_length()-1
   if k not in D:D[k]=x;break
   x^=D[k]
 return len(D)
stats=Counter()
for p in T:
 for q in T:
  A=(4,5,6);B=(4,5,6);C=(8,8^p[0],8^p[1]);D=(8,8^q[0],8^q[1])
  X=[dy(a,b)for a,b in zip(A,B)];Y=[dy(a,b)for a,b in zip(C,D)]
  Z=[dy(a^u,b^v)for a,b in zip(A,B)for u,v in zip(C,D)]
  I=[dy(a,v)for a,b in zip(A,B)for u,v in zip(C,D)]
  J=[dy(u,b)for a,b in zip(A,B)for u,v in zip(C,D)]
  z=rank(Z);l=rank(X+Y+Z);r=rank(X+Y+Z+I)-l;s=rank(X+Y+Z+J)-l
  stats[(z,l,r,s)]+=1
  if z<=5 and l==6+z and r==9 and s==9:print('SURVIVOR',p,q)
print(dict(sorted(stats.items())))
assert sum(stats.values())==36
