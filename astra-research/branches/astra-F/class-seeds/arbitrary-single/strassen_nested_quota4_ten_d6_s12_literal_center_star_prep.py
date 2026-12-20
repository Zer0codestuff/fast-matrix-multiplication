#!/usr/bin/env python3
from pathlib import Path
from collections import defaultdict, Counter
import json,sys
N='strassen_nested_quota4_ten_d6_s12'
F=[list(map(int,l.split()))[:-1] for l in open('strassen_nested_quota3_corrected_geometry_d6_s12_distance_m0.txt')]
LL=((0,1,5),(0,2,3),(0,4,6))
def modes(f):return tuple(j for j,es in enumerate(LL) if all(f[e] for e in es))
assert len(F)==317
A=defaultdict(set);n=0
mode=sys.argv[1] if len(sys.argv)>1 else 'both'
assert mode in ('both','repeated','nodouble')
for l in open(N+'_pinned_singleton_split_m0.txt') if mode!='nodouble' else ():
 tag,*v=l.split();v=list(map(int,v))
 if tag=='center':
  row,q,g,c,p,t,a,b,R,S,M,*H=v
  assert len(H)==7 and c in (187,194)
  A[q,g,c,modes(F[q])].add((p,t,a,b,M));n+=1
 else:assert tag=='query'
print('raw repeated-center candidates',n,'compressed',sum(map(len,A.values())),flush=True)
B=defaultdict(int)
if mode!='repeated':
 with open(N+'_nondoubled_centers_rankspan_m0.txt') as O:
  for l in O:
   j,q,g,c,n,*V=map(int,l.split())
   md=tuple(V[:n]);assert md==modes(F[q])
   Z,M,N0=V[n:];c0=A[q,g,c,md]
   for k in range(N0):
    a,b,w=map(int,next(O).split());assert w&M==w
    c0.add((0,0,a,b,w));B[c]+=1
print('raw nondoubled center anchors',dict(B),'total group rows',len(A), 'centers',sum(map(len,A.values())),flush=True)
with open(N+'_literal_center_star_'+mode+'_m0.in','w') as Out:
 for (q,g,c,md),C in sorted(A.items()):
  if not C:continue
  print(q,g,c,len(md),*md,*F[q],len(C),file=Out)
  for R in sorted(C):print(*R,file=Out)
