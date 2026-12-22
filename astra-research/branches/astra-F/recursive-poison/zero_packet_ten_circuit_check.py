#!/usr/bin/env python3
"""Independent profile count, then recompute lifts on surviving ten-product tapes."""
import itertools as I
from pathlib import Path
import json
P=Path(__file__).parent
def rank(L):
 B={}
 for x in L:
  while x:
   k=x&-x
   if k not in B: B[k]=x;break
   x^=B[k]
 return len(B)
A={t for t in I.combinations_with_replacement(range(1,8),10) if rank(t)==3}
raw=len(A); prof=[]
G=[]
for u,v,w in I.permutations(range(1,8),3):
 if u^v==w: continue
 G.append([0,u,v,u^v,w,u^w,v^w,u^v^w])
while A:
 t=min(A); prof.append(t)
 for g in G:A.discard(tuple(sorted(g[x] for x in t)))
assert raw==7560 and len(prof)==82
xyz={}
for x,y,z in I.product(range(1,8),range(1,16),range(1,16)):
 # Mode C fastest in the primary code; here it is slowest.
 xyz[x,y,z]=sum(1<<(12*k+3*j+i) for i in range(3) for j in range(4) for k in range(4)
                  if x>>i&1 and y>>j&1 and z>>k&1)
pats=set();N=0;minrank=48;maxrank=0
for row in (P/'zero_packet_ten_circuit_cases.log').read_text().splitlines():
 if not row.startswith('circuit '): continue
 T=tuple((a&7,(a>>3)&15,a>>7) for a in map(int,row.split()[1:]))
 assert len(T)==10
 a,b,c=zip(*T);assert a in prof;pats.add(a)
 col=[xyz[x,y,z] for x,y,z in T]
 assert rank(col)==9 
 carry=0
 for k in range(48):
  cnt=sum((s>>k)&1 for s in col)
  assert cnt%2==0
  carry|=((cnt//2)&1)<<k
 jac=[]
 for x,y,z in T:
  jac.extend(xyz[1<<e,y,z] for e in range(3))
  jac.extend(xyz[x,1<<e,z] for e in range(4))
  jac.extend(xyz[x,y,1<<e] for e in range(4))
 r=rank(jac);assert rank(jac+[carry])==r
 minrank=min(r,minrank);maxrank=max(r,maxrank);N+=1
res=dict(raw_A=raw,A_orbits=len(prof),surviving_A_orbits=len(pats),tapes=N,
         minimum_jacobian_rank=minrank,maximum_jacobian_rank=maxrank,obstructing=0)
assert N==39184
print(json.dumps(res,sort_keys=True))
(P/'zero_packet_ten_circuit_check_result.json').write_text(json.dumps(res,indent=2)+'\n')
