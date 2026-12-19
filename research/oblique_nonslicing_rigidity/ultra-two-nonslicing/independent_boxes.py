"""Independent checker using cost-budget bitsets, not volume minimization."""
import itertools as I,json,math,sys
from pathlib import Path
p=Path(__file__).parent
T={tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in (p/'small_prices.tsv').read_text().splitlines()}
F=lambda s:T[tuple(sorted(s))]
def possible(D,budget):
 v=math.prod(D); axes=[range(1,x+1) for x in D];pool=[]
 for s in I.product(*axes):
  if s!=D:pool.append((s,math.prod(s),F(s)))
 out=[]
 for a,u,c in pool:
  if c*v>budget*u:continue
  b=budget-c;rest=v-u; coins=set()
  for s,w,k in pool:
   if k<=b and k*u>=c*w and any(a[i]<=D[i]-s[i] for i in range(3)):coins.add((k,w))
  # bits[j][h] iff some multiset of remaining boxes of exact cost j has volume h.
  mask=(1<<(rest+1))-1;bits=[1]+[0]*b
  for j in range(1,b+1):
   t=0
   for k,w in coins:
    if k<=j:t|=bits[j-k]<<w
   bits[j]=t&mask
  if any(k>>rest for k in bits):out.append(a)
 return out
for rec in json.loads((p/'small_certificate.json').read_text()):
 t=tuple(rec['target']);floor=rec['lower']; survivors=possible(t,floor-1);assert not survivors,(t,floor,survivors)
 if floor==rec['slab_upper']:
  at_cap=possible(t,floor);assert set(at_cap)==set(map(tuple,rec['anchors_at_bound']));print(t,floor,'sharp; possible minimizing anchor shapes:',at_cap)
 else:print(t,'lower bound',floor,'upper bound',rec['slab_upper'])
