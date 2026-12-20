"""Exact outside-coset geometry of every rank-one-generated 4D size-(4,5) palette."""
from binary425_D266_inner_extremal_444_SAT import cases,inc,dy
from binary425_D240_order4_invariant_linear_obstruction import bits
from itertools import product
from pathlib import Path
import json
def rank(V):
 R={}
 for v in V:
  while v:
   p=v.bit_length()-1
   if p not in R:R[p]=v;break
   v^=R[p]
 return len(R)
atlas=[]
for ia,(a,b) in enumerate(cases()):
 A,B=inc(a),inc(b);K=[dy(a,b,5)for a,b in zip(A,B)]
 C={sum([],[]).__len__():0};C={}
 for n in range(16):
  v=0
  for i in bits(n):v^=K[i]
  C[v]=n
 R=[(u,v,C[dy(u,v,5)])for u,v in product(range(1,16),range(1,32))if dy(u,v,5) in C]
 L=[]
 for s in range(1,16):
  I=[(u,v,w)for u,v,w in R if (s&w).bit_count()%2==0]
  O=[(u,v,w)for u,v,w in R if (s&w).bit_count()%2==1]
  if rank(w for _,_,w in I)!=3:continue
  L.append(dict(s=s,inside=I,outside=O,outside_A=sorted(set(u for u,_,_ in O)),outside_B=sorted(set(v for _,v,_ in O))))
 T=dict(case=ia,relations=[a,b],rows=A,cols=B,hyperplanes=L)
 atlas.append(T)
 print(f'{ia:02}',a,b,[(W['s'],len(W['outside_A']),len(W['outside_B']),len(W['outside']))for W in L])
Path('binary425-D341-four-dimensional-color-kernel-atlas.json').write_text(json.dumps(atlas,indent=2)+'\n')
