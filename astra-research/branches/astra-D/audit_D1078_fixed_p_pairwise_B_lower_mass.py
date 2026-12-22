#!/usr/bin/env python3
"""Independent targeted p8,p11 lower-mass replay at actual two-binade grid."""
from bisect import bisect_left
from fractions import Fraction as Q
from pathlib import Path
import json,hashlib
P=Path('../astra-B/sparse-cycle-amplification/FIXED-PRECISION-PAIRWISE-WRONG-ULP-ATTRACTOR-REPLAY.json')
assert hashlib.sha256(P.read_bytes()).hexdigest()=='c500eda37b32414956901bb56ec669625971c6768185619790581dfa282797e2'
J=json.loads(P.read_text())
B=2**96
results=[]
for p in (8,11):
 H=2**(p-1)
 grid=tuple(range(H,2*H))+tuple(range(2*H,4*H+1,2))
 def choose(s,D,odd):
  q,r=divmod(s,D)
  ix=bisect_left(grid,q+bool(r))
  y=grid[ix]
  if s==y*D:return y
  x=grid[ix-1]
  L=s-x*D;R=y*D-s
  if L!=R:return x if L<R else y
  parity=lambda z:(z if z<2*H else z//2)%2
  assert parity(x)!=parity(y)
  return x if parity(x)==odd else y
 f=[0]*(4*H+1)
 for x in range(H,2*H):
  for y in range(x,2*H):f[choose(x*y,H,0)]+=2-int(x==y)
 assert sum(f)==H**2
 for odd,key in enumerate(('precisions','ties_odd_additions')):
  h=next(z for z in J[key]if z['p']==p)
  q=h['Q'];assert q==9*H//4-2*odd
  gap=min(abs(x-q)for x in grid if x!=q)
  ratio=max(Q(abs(choose(x+q,2,odd)-q),abs(x-q))for x in grid if x!=q)
  assert ratio<=Q(2,3) and gap==2
  rank={k:choose(k,2,odd)for k in range(2*H,8*H+1)}
  V=[d*(B//H**2)for d in f]
  idx={z['height']:z for z in h['history']}
  for n in range(1,2*(p-1)+9):
   nz=[i for i,v in enumerate(V)if v];lo=min(nz);hi=max(nz)
   # Independent fixed 200-bit packing; true coefficient <= B² < 2²⁰⁰.
   z=int.from_bytes(b''.join(v.to_bytes(25,'little')for v in V[lo:hi+1]),'little')
   raw=z**2
   data=raw.to_bytes(25*(2*(hi-lo)+1),'little')
   W=[0]*len(V)
   for i in range(2*(hi-lo)+1):W[rank[2*lo+i]]+=int.from_bytes(data[25*i:25*i+25],'little')
   assert sum(W)==sum(V)**2 and sum(W)<=B**2
   V=[w//B for w in W]
   if n in idx:
    z=idx[n];e=B-sum(V);mom=Q(sum(v*(i-q)**2 for i,v in enumerate(V))+e*max(abs(i-q)for i in grid)**2,B)
    assert Q(z['mass_omitted_upper'])==Q(e,B)
    assert Q(z['second_moment_upper'])==mom
    assert Q(z['mass_at_attractor_lower'])==Q(V[q],B)
  assert mom<Q(2,5)
  mid=Q(idx[2*(p-1)+4]['mass_at_attractor_lower'])
  results.append(dict(p=p,odd=odd,ratio=str(ratio),finite_width_mass=str(mid),M2_upper=str(mom)))
  print(results[-1],flush=True)
d=json.dumps(results,indent=2)+'\n';Path('audit-D1078-p8-p11-pairwise-rounding-lower-mass.json').write_text(d)
print(hashlib.sha256(d.encode()).hexdigest())
