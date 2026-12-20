#!/usr/bin/env python3
from pathlib import Path
import json
L=((0,1,5),(0,2,3),(0,4,6));T=L[2]
S=json.load(open('strassen_nested_quota4_rank4_outer_profile_union_m0.json'))['swap']
S=[tuple(range(7))]+[tuple(x) for x in S]
A=set()
def encode(V):return sum(u*5**i for i,u in enumerate(V))
def decode(x):return [(x//5**i)%5 for i in range(7)]
for r in range(3):A.add(tuple(4 if u>>r&1 else 0 for u in range(1,8)))
A.add((3,)*7) # explicit relaxation includes all cases of rank ≤3
for fn in ('strassen_nested_quota5_rank4_invertible_line_joint_atlas_m0.txt','strassen_nested_quota5_rank4_singular_line_joint_atlas_r2_m0.txt','strassen_nested_quota5_rank4_singular_line_joint_atlas_r3_m0.txt'):
 H=set()
 for l in open(fn):
  if not l.startswith('line '):continue
  t,m,k=l.split();m=int(m);V=decode(int(k));E=L[m]
  for p in S:
   M=tuple(p[e] for e in E)
   if set(M)!=set(T):continue
   Q=[]
   for u in range(1,8):
    v=sum(((u>>T.index(M[j]))&1)<<j for j in range(3))
    Q.append(V[v-1])
   H.add(tuple(Q))
 A|=H
 print(fn,'line2 projected mixed rank profiles',len(H))
M={a for a in A if not any(a!=b and all(x<=y for x,y in zip(a,b)) for b in A)}
Z={encode(x) for x in M}
for j in range(7):
 C=set()
 for i in Z:
  for k in range((i//5**j)%5+1):C.add(i-k*5**j)
 Z=C
print('maximal',len(M),'all accepted',len(Z),'census',5**7)
Path('strassen_nested_quota5_rank4_line_mask_union_m0.in').write_text('\n'.join(map(str,sorted(Z)))+'\n')
Path('strassen_nested_quota5_rank4_line_mask_union_m0.json').write_text(json.dumps({'profiles':len(A),'maximal':sorted(M),'dominated_ordered_profiles':len(Z)},indent=1)+'\n')
