#!/usr/bin/env python3
from fractions import Fraction as F
import random,json
eta=F(1,2**20);alpha=F(1,256);gamma=F(1,1024);D0=1024
assert 1+20/eta < 2**25 and 5*eta <= F(1,2**17)
assert 2*16+25-17*8 < -4*16
assert F(16,D0**2) < gamma/4 and gamma==alpha/4
assert 2*D0/eta <= 2**31
for L in range(80,200):
 assert 31-L <= -F(L,2) and 1-F(3*L,8) <= -F(L,4)
 assert F(L,4)*alpha == F(L,1024)
for h in range(1,30):
 for s in range(100):
  for L in [80,81,129,256,1024]:
   K=(4096*(s+20*h)+L-1)//L
   assert L*K>=4096*(s+20*h)
   assert s+2-F(L*K,1024)<=2-3*s-80*h
rng=random.Random(27429)
windows=0
for n in [32,33,48,64,96,128]:
 for k in [1,2,7,n,n*n//8,n*n//2,n*n]:
  for _ in range(20):
   root=int(k**0.5)
   # exact integer Q chosen conservatively, Q<=n sqrt k/16
   Q=n*root//16
   assert 256*Q*Q<=n*n*k
   QA=rng.randrange(Q+1)
   rows=[0]*n;cols=[0]*n
   for _ in range(QA): rows[rng.randrange(n)]+=1
   for _ in range(Q-QA): cols[rng.randrange(n)]+=1
   heavyA={i for i in range(n) if 2*rows[i]>=n}
   heavyB={j for j in range(n) if 2*cols[j]>=n}
   assert len(heavyA)*len(heavyB)*64<=k
   E=[divmod(x,n) for x in rng.sample(range(n*n),k)]
   X=[(i,j) for i,j in E if i not in heavyA]
   Y=[(j,i) for i,j in E if j not in heavyB]
   G=max(X,Y,key=len)
   assert len(G)*128>=63*k
   counts=[0]*n
   for i,j in G:counts[i]+=1
   C=sum(min(c,n//16) for c in counts)
   assert C*256>=k
   assert F(C)-gamma*k>=F(3,4)*C
   windows+=1
# Offset averaging and leftover count in exact arithmetic.
offsets=0
for T in [11,31,128,1000]:
 for Q in range(1,min(T,41)):
  states=[rng.randrange(100000) for _ in range(T-1)]
  sums=[sum(states[t-1] for t in range(1,T) if t%Q==r) for r in range(Q)]
  assert sum(sums)==sum(states)
  assert Q*min(sums)<=sum(states)
  offsets+=1
for d in range(1,256):
 for leftover in range(d+1):
  maxgood=(1-gamma)*(d-leftover)+leftover
  if maxgood>=(1-gamma/4)*d:
   assert 4*leftover>=3*d
print(json.dumps({"window_fixtures":windows,"offset_fixtures":offsets,"exact_constants":"PASS","leftover_cases":sum(d+1 for d in range(1,256))},sort_keys=True))
