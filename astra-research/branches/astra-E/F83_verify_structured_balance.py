"""Independent exact rational fixture and integer shape replay for F83."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib, json, math
here=Path(__file__).parent
p=here.parents[2]/'.local/ref/FastMatrixMultiplication/schemes/results/serendipitous_base/3x4x8_m75_1f21cc0b33b87b24f0799a10a0b965560a9d130c_Q.json'
pub=(3,4,8)
raw=p.read_bytes(); J=json.loads(raw); assert tuple(J['n'])==pub and int(J['m'])==75 and J['z2'] is False
schemes=[]
for m,dim in zip('uvw',(12,32,24)):
  assert all(len(v)==dim for v in J[m])
  schemes.append([tuple((i,Q(r)) for i,r in enumerate(v) if Q(r)) for v in J[m]])
G=defaultdict(list); total=defaultdict(Q)
for i,(a,b,c) in enumerate(zip(*schemes)):
  z=a[0][1]; G[tuple((j,v/z) for j,v in a)].append((i,z))
  for (x,u),(y,v),(w,h) in product(a,b,c):total[x,y,w]+=u*v*h
assert all(total[i,j,k]==bool(i//4==k%3 and i%4==j//8 and j%8==k//3) for i,j,k in product(range(12),range(32),range(24)))
# Direct replay as linear restriction into an explicit sum of 15 <1,1,2> plus 15 <1,1,3>.
blocked=defaultdict(Q)
for a,grp in G.items():
  for i,s in grp:
    _,b,c=[V[i] for V in schemes]
    for (x,u),(y,v),(w,h) in product(a,b,c):blocked[x,y,w]+=u*s*v*h
assert {k:v for k,v in blocked.items() if v}=={k:v for k,v in total.items() if v}
hist=Counter(map(len,G.values())); assert hist=={2:15,3:15}
steps={}
for s in sorted(hist):
  q=(Q(1,4),Q(s,8),Q(1,3))
  assert q[0]**2 < q[1]*q[2] and q[2]**2 > q[0]*q[1]
  steps[s]=list(map(str,q))

def descendants(steps,ns,threshold):
  """Integer simulated reachable shapes; the theorem is not inferred empirically."""
  seen=set();depth=0; ratio=Q(1)
  while ns:
    ns-=seen
    for a,b,c in ns:ratio=max(ratio,Q(a,c))
    seen|=ns
    ns={tuple(sorted(f(a,b,c),reverse=True)) for a,b,c in ns if c>threshold for f in steps}
    depth+=1
  return dict(exact_reachable_shapes=len(seen), depth_batches=depth, observed_max_aspect=str(ratio))
N={1,2,3,7,12,16,19,20,48,120,240,1001,10**3,10**4,10**5,10**6}
N|={x*10**k+i for k in range(1,7) for x in (1,2,7) for i in (-1,0,1)}
ceil=lambda p,d:(p+d-1)//d
scope=descendants([lambda a,b,c,s=s:(ceil(a,4),s*ceil(b,8),ceil(c,3)) for s in hist],{(n,n,n) for n in N},20)
sec=descendants([lambda a,b,c,s=s:(ceil(a,6),ceil(b,6),s*ceil(c,6)) for s in (1,2)],{(n,n,n) for n in N},20)
assert Q(sec['observed_max_aspect'])<=2
lo,hi=Q(2,3),Q(1)
for _ in range(50):
   t=(lo+hi)/2
   if sum(v*(s/96)**float(t) for s,v in hist.items())>1:lo=t
   else:hi=t
R=dict(source=str(p.relative_to(here.parents[2])),source_sha256=hashlib.sha256(raw).hexdigest(),all_brent_coefficients=12*32*24,mismatches=0,structured_term_groups=[g for g in G.values()],hist=hist,ordered_scales=steps,root_3t_approx=3*float((lo+hi)/2),shape_integer_reachability=scope,known_KMW_rank153_square_geometry=sec)
R['structured_term_groups']=[[(i,str(z)) for i,z in g] for g in G.values()]
(here/'F83-RECTANGULAR-348-EXACT-BALANCED-CERTIFICATE.json').write_text(json.dumps(R,indent=2)+'\n')
print({k:v for k,v in R.items() if k!='structured_term_groups'},flush=True)
