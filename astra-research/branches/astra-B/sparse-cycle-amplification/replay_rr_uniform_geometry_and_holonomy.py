#!/usr/bin/env python3
"""Small original GS tower: exact rational field algebra, RR ideals, and conditional holonomy."""
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import json
from pathlib import Path
rt=Path(__file__).parent
def pmul(a,b):
 q=0
 while b:
  if b&1:q^=a
  a<<=1;b>>=1
 return q
def pdiv(a,b):
 assert b
 q=0
 while a and a.bit_length()>=b.bit_length():
  i=a.bit_length()-b.bit_length()
  q^=1<<i;a^=b<<i
 return q,a
def pgcd(a,b):
 while b:a,b=b,pdiv(a,b)[1]
 return a
def norm(a,b=1):
 assert b
 if not a:return 0,1
 g=pgcd(a,b);n=tuple(pdiv(u,g) for u in (a,b))
 assert not n[0][1] and not n[1][1]
 return n[0][0],n[1][0]
def add(x,y):return norm(pmul(x[0],y[1])^pmul(x[1],y[0]),pmul(x[1],y[1]))
def mul(x,y):return norm(pmul(x[0],y[0]),pmul(x[1],y[1]))
def div(x,y):return norm(pmul(x[0],y[1]),pmul(x[1],y[0]))
Z=(0,1); I=(1,1); T=(2,1);R=(4,3);v=add(I,div(I,R))
zero=(Z,)*4
basis=[tuple(I if i==j else Z for i in range(4)) for j in range(4)]
def sct(a,x):return tuple(mul(a,u) for u in x)
def va(x,y):return tuple(add(a,b) for a,b in zip(x,y))
@lru_cache(None)
def mono(y,z):
 if z>=2:return va(va(mono(y,z-1),mono(y,z-2)),sct(v,mono(y+1,z-2)))
 if y>=2:return va(mono(y-1,z),sct(R,mono(y-2,z)))
 return basis[y+2*z]
def vm(x,y):
 r=zero
 for i,j in product(range(4),repeat=2):
  r=va(r,sct(mul(x[i],y[j]),mono((i&1)+(j&1),(i>>1)+(j>>1))))
 return r
def solve(A,b):
 n=len(b);m=len(A)
 M=[list(x)+[y] for x,y in zip(zip(*A),b)]
 assert len(M)==n and len(M[0])==m+1
 r=0;loc=[]
 for j in range(m):
  ch=next((k for k in range(r,n) if M[k][j][0]),None)
  if ch is None:continue
  M[ch],M[r]=M[r],M[ch]
  v=M[r][j];M[r]=[div(u,v) for u in M[r]]
  for k in range(n):
   if k==r:continue
   v=M[k][j];M[k]=[add(u,mul(v,w)) for u,w in zip(M[k],M[r])]
  r+=1;loc.append(j)
 if any(M[k][-1][0] for k in range(r,n)):return r,None
 v=[Z]*m
 for k,j in enumerate(loc):v[j]=M[k][-1]
 return r,v
pr=None
stats=Counter()
for c in range(8):
 alpha=va(basis[1],sct((c,1),basis[2]))
 powers=[basis[0]]
 for i in range(4):powers.append(vm(powers[-1],alpha))
 rank,coef=solve(powers[:4],powers[4])
 stats[f'primitive_scan_rank_{rank}']+=1
 if rank==4:
  pr=(c,coef);break
assert pr
c,co=pr
primitive_c=c
alpha=va(basis[1],sct((c,1),basis[2]))
p=[basis[0]]
for i in range(4):p.append(vm(p[-1],alpha))
eq=p[-1]
for r,u in zip(co,p):eq=va(eq,sct(r,u))
assert eq==zero
delta=1
for n,d in co:delta=pmul(delta,d)
power=1;ct={}
for i in reversed(range(4)):
 power=pmul(power,delta);n,d=co[i]
 q,r=pdiv(pmul(n,power),d);assert not r
 ct[i]=q
assert any(k%2 and v for k,v in ct.items()) # separability in characteristic 2
# Formal exact pole/cancellation certificate on the lower y-level.
# theta=(t+1)*y. Integral finite discriminant is (t+1)^2, and
# the only possible p-index elements (theta+c)/(t+1), c=0,1,
# each have a pole at its unique ramified t=1 branch.
K=8;mask=(1<<K)-1
ser=sum(1<<i for i in range(2,K));yr=0
while ser:
 yr^=ser;ser=pmul(ser,ser)&mask
assert (pmul(yr,yr)^yr)&mask==sum(1<<i for i in range(2,K))
theta1=pmul(yr^1,3)&mask;theta0=pmul(yr,3)&mask
assert theta1&3==3 and theta0&3==0
for a,b in product(range(32),range(16)):
 infinity=min(4-2*(a.bit_length()-1) if a else 100,
              1-2*(b.bit_length()-1) if b else 100)
 assert infinity>=-5
 if (a^pmul(b,theta1))&3:continue
 stats['RR_numerators_in_deg7_space']+=1
 if (a^pmul(b,theta0))&3:stats['RR_numerators_with_split_pole']+=1
assert stats['RR_numerators_in_deg7_space']==128
# Point scan and primitive/integral equation over odd presented residue fields.
for m,mod in ((3,11),(5,37),(7,131)):
 Q=1<<m
 def fm(a,b):return pdiv(pmul(a,b),mod)[1]
 def fp(a,r):
  z=1
  while r:
   if r&1:z=fm(z,a)
   a=fm(a,a);r>>=1
  return z
 def peval(f,a):
  u=0
  for i in reversed(range(f.bit_length())):u=fm(u,a)^(f>>i&1)
  return u
 assert fp(2,Q)==2 and pgcd(mod,6)==1
 sol={}
 for a in range(Q):sol.setdefault(fm(a,a)^a,[]).append(a)
 for t in range(2,Q): # all nonbinary have full degree since m prime
  rhs=fm(fm(t,t),fp(t^1,Q-2))
  for y in sol.get(rhs,[]):
   if y==1:continue
   rr=fm(fm(y,y),fp(y^1,Q-2))
   for z in sol.get(rr,[]):
    stats['full_degree_etale_points']+=1
    d=peval(delta,t)
    if not d:continue
    a=y^fm(peval(c,t),z);th=fm(a,d)
    eq=fp(th,4)
    for k,v0 in ct.items():eq^=fm(peval(v0,t),fp(th,k))
    assert eq==0
    stats['integral_primitive_residue_checks']+=1
assert stats['full_degree_etale_points']>0
# Compare conditional cycle sampler with all uniform independent samples.
D=3;G=list(permutations(range(D))); cycles={(1,2,0),(2,0,1)}
def hol(sext):
 r=[]
 for c in range(D):
  a=c
  for i,p in enumerate(sext):a=p[a] if i%2==0 else p.index(a)
  r.append(a)
 return tuple(r)
direct={p for p in product(G,repeat=6) if hol(p) in cycles}
built=set()
for prefix in product(G,repeat=5):
 for cycle in cycles:
  P=[None]*D
  for c in range(D):
   a=c
   for i,p in enumerate(prefix):a=p[a] if i%2==0 else p.index(a)
   P[cycle[c]]=a
  built.add((*prefix,tuple(P)))
assert direct==built and len(built)==len(G)**6//D
stats['conditioned_permutation_samples']=len(built)
out=dict(primitive_trial=primitive_c,primitive_minpoly=[list(v) for v in co],scaled_denominator=delta,
         scaling_coefficients=ct,**stats)
print(out)
(rt/'RR-SUNIT-UNIFORM-GEOMETRY-AND-HOLONOMY-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
