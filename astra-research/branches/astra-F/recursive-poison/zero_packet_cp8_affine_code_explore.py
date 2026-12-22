#!/usr/bin/env python3
"""Explore eight-term full-bank affine-cube duals for a <28 product witness."""
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path
import json
from zero_packet_cp7_full_bank import bits,rep,ip,span,rref,mask,solve
P=Path(__file__).parent
N=8
def reps():
 def codes():
  for d in range(6):
   for t in rref(N,d):
    S=span(t)
    if not any(x.bit_count()==1 for x in S):yield mask(S),t
 G=[]
 for a,b,c in product(range(1,8),repeat=3):
  if a==b or c in (a,b,a^b):continue
  t=[reduce(xor,((a,b,c)[j] for j in bits(x)),0) for x in range(8)]
  for o in range(8):
   g=[x^o for x in t]
   G.append(tuple(sum(1<<g[j] for j in bits(x)) for x in range(1<<N)))
 assert len(G)==1344
 seen=set();n=0;C=[]
 for m,t in codes():
  n+=1
  if m not in seen:
   L=list(bits(m)); C.append(t)
   for g in G:seen.add(mask(g[x] for x in L))
 assert n==len(seen)
 return C,n
def leg(B,C):
 Y,Z=span(B),span(C)
 d,e=len(B),len(C)
 def half(E):
  V=[0];H=[0]
  for x in E:
   H+=[c^(t&x) for t,c in zip(V,H)]
   V += [t^x for t in V]
  return H
 HB,HC=half(B),half(C)
 KB={w for w in range(256) if all(not ip(w,b) for b in B)}
 KC={w for w in range(256) if all(not ip(w,b) for b in C)}
 Xx=[tuple(x for x in range(1,256) if x&z in KB) for z in range(256)]
 for j,y in enumerate(Y):
  if not j:continue
  for k,z in enumerate(Z):
   if not k or y&z:continue
   bc=(HB[j]&z)^(HC[k]&y)
   jk=sum(k<<(e*a) for a in bits(j))
   for x in Xx[z]:
    if x&y not in KC:continue
    ev=ip(x,bc)
    yield sum(jk<<(d*e*u) for u in bits(x)),ev,(x,j,k)
def main():
 B=[255,170,204,240]
 Cs,n=reps(); print('C_space_orbits',len(Cs),'unquotiented',n,flush=True)
 pos=[];tot=0
 for R in Cs:
  C=rep(x for x in range(256) if all(not ip(x,r) for r in R))
  A=list(leg(B,C));tot+=len(A)
  H=solve(A)
  if H is not None:
   V=dict(B=B,C=C,K_C=R,atoms=len(A),terms=H,naive_len=len(H))
   print('obstruction',len(C),R,'atoms',len(A),'length',len(H),flush=True)
   pos.append(V)
 z=dict(orbits=len(Cs),positive=len(pos),total_legal=tot,profiles=pos)
 print('final',len(Cs),len(pos),tot,flush=True)
 (P/'zero_packet_cp8_affine_code_explore_result.json').write_text(json.dumps(z,indent=2)+'\n')
if __name__=='__main__':main()
