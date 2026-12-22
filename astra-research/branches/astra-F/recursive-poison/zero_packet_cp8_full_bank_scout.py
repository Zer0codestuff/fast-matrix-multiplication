#!/usr/bin/env python3
"""Seven-point excluded minor plus one element: CP8 full-bank high-margin scout."""
from itertools import permutations
from pathlib import Path
import json
from collections import Counter
from zero_packet_cp7_full_bank import bits,ip,rref,rep,span,mask,solve
from zero_packet_cp8_affine_code_explore import leg
P=Path(__file__).parent
L=[sum(1<<(a-1) for a in range(1,8) if a>>j&1) for j in range(3)]
W=rep(x for x in range(128) if all(not ip(x,b) for b in L))
def base_maps():
 for p in permutations(range(8)):
  t=[0]*256
  for x in range(1,256):m=x&-x;t[x]=t[x-m]^(1<<p[m.bit_length()-1])
  yield bytes(t)
def source_B():
 raw=set()
 for n,L0 in [('F',L),('F*',W)]:
  for x in range(1,1<<len(L0)):
   raw.add(mask(span([y|(((x>>j)&1)<<7) for j,y in enumerate(L0)])))
  raw.add(mask(span([*L0,128])))
  seen=set()
  for t in range(128):
   if t in seen:continue
   raw.add(mask(span([*L0,t+128])))
   seen.update(t^y for y in span(L0))
 return sorted(raw)
def all_C():
 for r in range(3):
  for B in rref(8,r):
   Z=span(B)
   if not any(z.bit_count()==1 for z in Z):yield mask(Z),B
def compressed_reps():
 maps=list(base_maps());raw=source_B();seen=set()
 for m in raw:
  if m in seen:continue
  L=list(bits(m));stab=[]
  for t in maps:
   z=mask(t[w] for w in L);seen.add(z)
   if z==m:stab.append(t)
  yield rep(L),stab
def run():
 CN=list(all_C()); total=0; shapes=Counter(); pos=[]
 for j,(B,G) in enumerate(compressed_reps()):
  seen=set(); k=0;bd=0; legal=0
  for m,R in CN:
   if m in seen:continue
   r=list(bits(m));seen.update(mask(g[t] for t in r) for g in G)
   C=rep(x for x in range(256) if all(not ip(x,v) for v in R))
   A=list(leg(B,C));legal+=len(A); k+=1
   T=solve(A)
   if T is None:continue
   bd+=1
   V=dict(B=B,C=C,K_C=R,atoms=len(A),terms=T,len=len(T),B_id=j)
   pos.append(V)
   if len(T)<28:print('short',j,V,flush=True)
  total+=k;shapes[len(B)]+=1
  print('B',j,B,'stabilizer',len(G),'C_charts',k,'legal',legal,'obstructed',bd,flush=True)
  (P/'zero_packet_cp8_full_bank_scout_result.json').write_text(json.dumps(dict(total_chart=total,positive=pos,shapes=shapes),indent=2)+'\n')
 print('total',total,'positive',len(pos),'short',sum(x['len']<28 for x in pos),flush=True)
if __name__=='__main__':run()
