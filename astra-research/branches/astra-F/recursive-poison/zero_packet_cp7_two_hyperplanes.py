#!/usr/bin/env python3
"""Binary length-seven duals with a Fano bank and two codimension-one banks."""
import json
from pathlib import Path
from random import Random
from zero_packet_cp7_full_bank import bits,xor,ip,span,rep,fano_acts,sf,solve
P=Path(__file__).parent
G=fano_acts()
L=[sum(1<<(a-1) for a in range(1,8) if a>>j&1) for j in range(3)]
W=rep(x for x in range(128) if all(not ip(x,b) for b in L))
rels=[q for q in range(1,128) if q.bit_count()>=2]
def orbit_rep():
 seen=set()
 for p in rels:
  for q in rels:
   p0,q0=sorted((p,q))
   if (p0,q0) in seen:continue
   yield p0,q0
   for g in G:seen.add(tuple(sorted((g[p],g[q]))))
R=list(orbit_rep())
def legal(B,p,q):
 A=rep(x for x in range(128) if not ip(x,p))
 C=rep(x for x in range(128) if not ip(x,q))
 X,Y,Z=[span(E) for E in (A,B,C)]
 IA,IB,IC=[[sf(E,i) for i in range(len(V))] for E,V in zip((A,B,C),(X,Y,Z))]
 d,e=len(B),len(C)
 KB={w for w in range(128) if all(not ip(w,b) for b in B)}
 compat=[[(i,x) for i,x in enumerate(X) if i and x&y in (0,q)] for y in range(128)]
 for j,y in enumerate(Y):
  if not j:continue
  for k,z in enumerate(Z):
   if not k or y&z not in (0,p):continue
   bc=[a*b for a,b in zip(IB[j],IC[k])]
   jk=sum(k<<(e*a) for a in bits(j))
   for i,x in compat[y]:
    if x&z not in KB:continue
    ev=sum(a*b for a,b in zip(IA[i],bc)); assert ev%2==0
    yield sum(jk<<(d*e*u) for u in bits(i)),(ev//2)&1,(i,j,k)
res=[]
for tag,B in [('Fano',L),('dual_Fano',W)]:
 total=0;bad=0
 for p,q in R:
  M=list(legal(B,p,q));total+=len(M)
  H=solve(M)
  if H is None:continue
  bad+=1
  t=solve(M,Random(p*128+q),128)
  if t is not None and len(t)<len(H):H=t
  print('obstruction',tag,p,q,'compatible',len(M),'length',len(H),flush=True)
  res.append(dict(B=B,tag=tag,A_relation=p,C_relation=q,terms=H,atoms=len(M)))
 print(tag,'orbits',len(R),'legal',total,'bad',bad,flush=True)
(P/'zero_packet_cp7_two_hyperplanes_result.json').write_text(json.dumps(res,indent=2)+'\n')
