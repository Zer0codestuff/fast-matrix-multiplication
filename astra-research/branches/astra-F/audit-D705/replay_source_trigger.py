#!/usr/bin/env python3
"""Independent source/trigger diagnostic. No external dependencies."""
from fractions import Fraction as F
from collections import defaultdict,deque,Counter
from itertools import product
from pathlib import Path
import json
P=Path(__file__).parent
H='H'; labels=('P','S','T','D',H)
def nexts(conf):
 p,x=conf
 if p==H:return None
 if p in ('P','D'):return ('S' if p=='P' else 'D',x+1)
 if x==0:return (H if p=='S' else 'D',x)
 wit=1/x;assert x*wit==1
 return ('T' if p=='S' else 'S',x-1)
def reached(q):
 p=q
 for i in range(80):
  if p[0]==H:return p,i
  p=nexts(p)
 return None
V=[(p,F(x,2)) for p in labels for x in range(-24,27)]
E=defaultdict(set)
for u in V:
 v=nexts(u)
 if v is not None:
  assert (u[1]-v[1]).denominator==1
  assert (r:=reached(u)) is None and reached(v) is None or (
   r is not None and (s:=reached(v)) is not None and r[0]==s[0] and r[1]==s[1]+1 )
  if v in V:E[u].add(v);E[v].add(u)
start=[('S',F(i)) for i in range(13)]
for u in start:
 seen={u};Q=deque([u])
 while Q:
  z=Q.popleft()
  for v in E[z]-seen:Q.append(v);seen.add(v)
 exact=reached(u)
 assert {v for v in seen if v[0]==H}==(set() if exact is None else {exact[0]})
 assert all(v[1].denominator==1 for v in seen)
 # An even source reaches the unique intended (H,0); odd source remains nonhalting.
 assert bool(exact)==(u[1]%2==0)
assert ('P',F(-1)) in E['S',F(0)]

# Arithmetic form of the OR selector. q_j are Boolean while u need not be.
vals=[F(-2),F(-1,2),F(0),F(1,2),F(1),F(3,2),F(2)]
wits=tuple(w for w in product(vals,repeat=4) if sum(w)==1)
or_cases=0
for q in product((F(0),F(1)),repeat=3):
 for u in vals:
  accept=any(all(wi*(1-v)==0 for wi,v in zip(w,(u,*q))) for w in wits)
  assert accept==(1 in q or u==1)
  or_cases+=1

# Strip anchor supports for the sole positive OR occurrence L and H probe copies J_j.
# Fingerprint each basis move at both endpoint assignments over Q.
def unit(x,k=1):return {x:F(k)}
def add(a,b,s=1):
 t=Counter(a);t.update({x:v*s for x,v in b.items()});return {x:v for x,v in t.items() if v}
def tape(A,B):
 t={}
 for a,b in zip(A,B):
  t=add(t,{(x,y):p*q for x,p in a.items() for y,q in b.items()})
 return t
def expose(u,H):
 K=unit('K')
 K=add(K,unit('tie'))
 for j in range(H):
  K=add(add(K,unit(('a',j))),unit(('z',j)))
 A=[K,add(unit('L'),unit('tie'))]
 B=[add(unit('K'),unit('d',u)),add(add(unit('L'),unit('OR')),unit('d',1-u))]
 for j in range(H):
  A.append(add(add(unit(('J',j)),unit(('a',j)),-1),unit(('z',j)),-1))
  B.append(add(add(unit(('J',j)),unit(('w',j))),unit('d',u)))
 target=tape(A,B)
 for i in range(1,len(A)):
  s=-1 if i==1 else 1
  A[0]=add(A[0],A[i],s); B[i]=add(B[i],B[0],-s)
  assert tape(A,B)==target
 assert A[0]==add(add(unit('K'),unit('L'),-1),{('J',j):F(1) for j in range(H)})
 assert not any(('a',j) in A[0] or ('z',j) in A[0] for j in range(H))
 return A,B
for H0 in (1,3,7):
 a,b=expose(F(1),H0);c,d=expose(F(0),H0)
 assert a==c and b[1:]==d[1:] and add(d[0],b[0],-1)==unit('d',-1)
 assert add(tape(c,d),tape(a,b),-1)=={(k,'d'):-v for k,v in a[0].items()}

res=dict(source_states=len(V),natural_starts=len(start),nonintegral_component_preserved=True,
        negative_predecessor_into_natural_halt_component=True,or_cases=or_cases,signed_exposure_probe_copies=[1,3,7])
(P/'replay_source_trigger_result.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res,sort_keys=True))
