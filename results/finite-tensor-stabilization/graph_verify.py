from itertools import product,combinations
from fractions import Fraction as F
import random,json
random.seed(20761224)
def check(k,gs):
 es=list(combinations(range(k),2))
 active=0
 for g in gs:
  for (u,v),w in zip(es,g):
   if w:active|=(1<<u)|(1<<v)
 cuts=[s for s in range(1<<k) if (s&active)==s]
 def prof(s):
  return tuple(sum(w for (u,v),w in zip(es,g) if bool(s>>u&1)!=bool(s>>v&1)) for g in gs)
 ps={s:prof(s) for s in cuts}
 M=max(sum(2**c for c in p) for p in ps.values())
 if not active:
  assert M==len(gs)
  return 0,0
 assert M>len(gs)
 sats=[s for s in cuts if sum(2**c for c in ps[s])==M]
 nested=0;critical=0
 for P in sats:
  for Q in sats:
   if P!=Q and P&Q==P and ps[P]==ps[Q]:nested+=1
  for C in sats:
   if P&C or ps[P]!=ps[C]:continue
   B=active^P^C
   if not B:continue
   aa=[];hh=[]
   for g in gs:
    def cross(S,T):return sum(w for (u,v),w in zip(es,g) if ((S>>u&1) and (T>>v&1)) or ((S>>v&1) and (T>>u&1)))
    a=cross(P,C);h=cross(P,B);assert h==cross(B,C)
    aa.append(a);hh.append(h)
   assert any(hh)
   assert sum(2**(a+h) for a,h in zip(aa,hh))==M
   critical+=1
 assert nested==critical
 return nested,critical
N=K=0
for k in (3,4):
 e=k*(k-1)//2
 for gs in product(list(product(range(2),repeat=e)),repeat=2):
  n,c=check(k,gs);N+=1;K+=n
for _ in range(4000):
 k=random.choice((4,5,6));e=k*(k-1)//2
 gs=[tuple(random.randrange(3) for _ in range(e)) for j in range(random.choice((2,3,4)))]
 n,c=check(k,gs);N+=1;K+=n
# Pairwise Cauchy equality for exact half-interpolation of even integer profiles.
jensen=0
profiles=list(product(range(0,7,2),repeat=3))
for c,d in product(profiles,repeat=2):
 R=sum(2**u for u in c);S=sum(2**u for u in d)
 v=sum(2**((u+w)//2) for u,w in zip(c,d))
 assert v*v<=R*S
 assert (v*v==R*S)==(len(set(u-w for u,w in zip(c,d)))==1)
 jensen+=1
contact=0
for a in range(1,41):
 for h in range(1,a+1):
  t=F(h,a);th=1-t*t/4;other=1+t/2
  assert a*th+h*other==a+h+F(h*h,4*a)
  for b in (0,1,7,32):
   t0=F(h,b+a)
   assert (b+a)*(1-t0*t0/4)+h*(1+t0/2)==b+a+h+F(h*h,4*(b+a))
   assert -F(b)*t0*t0/4+h*t0/2-a*t0*t0/4==F(h*h,4*(b+a))
   contact+=1
# Exact integer radical exponent separation for small positive t when pair exponents differ.
rad=0
tuples=list(product(range(5),repeat=4)) # exponents of 2,3 in A,H
for X,Y in zip(tuples[::3],tuples[1::3]):
 t=F(1,64)
 d=[-t*t*(X[j]-Y[j])/4+t*(X[j+2]-Y[j+2])/2 for j in (0,1)]
 assert X!=Y and any(d) and all(abs(v)<F(1,2) for v in d)
 rad+=1
print(json.dumps(dict(graph_direct_sums=N,nested_critical_pairs=K,jensen_identities=jensen,contact_controls=contact,radical_character_separation=rad),indent=2,sort_keys=True))
