import json
from itertools import product
from pathlib import Path
from binary425_D266_inner_extremal_444_SAT import dy
from binary425_D240_order4_invariant_linear_obstruction import bits
from functools import reduce
X=json.loads(Path('binary425-D342-mixed-clean5-outside-coset-geometry.json').read_text())
S={(tuple(tuple(y)for y in x['left']),tuple(tuple(y)for y in x['right']))for x in X['(3, 3)']}
def linear(C,x):return reduce(int.__xor__,(C[i]for i in bits(x)),0)
def span(C):
 R={0}
 for c in C:R|={x^c for x in R}
 return R
A=[(1,u,v)for u in range(1,8)for v in range(1,8)if len(span([1,u,v]))==8]
B=[(1,2,v)for v in range(1,8)if len(span([1,2,v]))==8]
O=[]
while S:
 x=min(S);orb=set()
 for a,b in product(A,B):
  t=tuple(tuple(sorted((linear(a,u),linear(b,v))for u,v in L))for L in x)
  orb.add(t)
 assert orb<=S
 S-=orb;O.append(x)
rows=[]
for A,B in O:
 print('orbit',len(rows),A,B)
 rows.append([A,B])
with Path('binary425-D343-mixed-clean5-coset-reps.txt').open('w')as f:
 for i,(A,B)in enumerate(rows):print(i,*[x for p in (*A,*B)for x in p],file=f)
print('canonical relative coset pairs',len(rows))
# Verify all external size-three cases are exactly two line blocks + one isolated basis tag.
F=json.loads(Path('binary425-D341-four-dimensional-color-kernel-atlas.json').read_text())
n=0
for c in F:
 A,B=c['rows'],c['cols'];K=[dy(a,b,5)for a,b in zip(A,B)]
 for H in c['hyperplanes']:
  O=H['outside']
  if len(O)!=3:continue
  n+=1;G=[dy(u,v,5)for u,v,_ in O];S=span(G)
  assert len(S)==8
  U=span([u for u,v,_ in O]);V=span([v for u,v,_ in O])
  I=[(u,v)for u,v,_ in H['inside']if u not in U and v not in V]
  assert len(I)==1 and len(span((*G,dy(*I[0],5))))==16
print('single insulated tag verified for all',n,'eligible size-three kernels')
