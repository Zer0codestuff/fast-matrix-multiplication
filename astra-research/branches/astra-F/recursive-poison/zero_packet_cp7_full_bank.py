#!/usr/bin/env python3
"""All seven-term binary dual presentations with one independent bank, Fano cases."""
from itertools import combinations, product
from pathlib import Path
from collections import Counter
import json
from random import Random

def bits(x):
 while x:
  i=x&-x;yield i.bit_length()-1;x^=i
def span(B):
 D=[0]
 for x in B:D+=[x^y for y in D]
 assert len(set(D))==len(D)
 return D
def mask(B):return sum(1<<x for x in B)
def rep(L):
 G=[]
 for x in L:
  if x not in span(G):G.append(x)
 return G
def ip(x,y):return (x&y).bit_count()%2
def sf(b,d):
 return [sum(row>>i&1 for j,row in enumerate(b) if d>>j&1) for i in range(7)]
def rref(n,r):
 for P in combinations(range(n),r):
  F=[tuple(j for j in range(p+1,n) if j not in P) for p in P]
  R=[tuple((1<<p)|sum(1<<j for j in J) for k in range(len(V)+1) for J in combinations(V,k))
     for p,V in zip(P,F)]
  yield from product(*R)
def all_C():
 for r in range(5):
  for B in rref(7,r):
   K=span(B)
   if any(x.bit_count()==1 for x in K):continue
   yield mask(K),B
def transvec(g):
 return [sum(1<<g[i] for i in bits(x)) for x in range(128)]
def xor(xs):
 from functools import reduce
 from operator import xor
 return reduce(xor,xs,0)
def fano_acts():
 T=[]
 for a in range(1,8):
  for b in range(1,8):
   if a==b:continue
   for c in range(1,8):
    if c in (a,b,a^b):continue
    act=[xor((a,b,c)[j] for j in bits(x))-1 for x in range(1,8)]
    T.append(transvec(act))
 assert len(T)==168
 return T
def legal(B,C):
 BY=span(B);CZ=span(C)
 d,e=len(B),len(C)
 intsB=[sf(B,y) for y in range(len(BY))]
 intsC=[sf(C,z) for z in range(len(CZ))]
 KB={x for x in range(128) if all(not ip(x,y) for y in B)}
 KC={x for x in range(128) if all(not ip(x,y) for y in C)}
 gs=[tuple(x for x in range(1,128) if x&q in KB) for q in range(128)]
 for y,Y in enumerate(BY):
  if not y:continue
  for z,Z in enumerate(CZ):
   if not z or Y&Z:continue
   cs=[a*b for a,b in zip(intsB[y],intsC[z])]
   yz=sum(z<<(e*j) for j in bits(y))
   for x in gs[Z]:
    if x&Y not in KC:continue
    s=sum(cs[j] for j in bits(x))
    assert s%2==0
    v=sum(yz<<(d*e*i) for i in bits(x))
    yield v,(s//2)&1,(x,y,z)
def solve(atoms,rng=None,it=1):
 cols=list(range(len(atoms)));best=None
 for _ in range(it):
  F={}
  if rng is not None:rng.shuffle(cols)
  for i in cols:
   x,h,t=atoms[i];k=1<<i
   while x:
    p=x.bit_length()-1
    if p not in F: F[p]=(x,h,k);break
    b,s,w=F[p];x^=b;h^=s;k^=w
   else:
    if h and (best is None or k.bit_count()<best.bit_count()): best=k
 if best is not None:
  assert xor(atoms[j][0] for j in bits(best))==0
  assert xor(atoms[j][1] for j in bits(best))==1
  return [atoms[j][2] for j in bits(best)]
 return None

if __name__=="__main__":
 L=[sum(1<<(a-1) for a in range(1,8) if a>>j&1) for j in range(3)]
 W=rep(x for x in range(128) if all(not ip(x,b) for b in L))
 P=Path(__file__).parent
 G=fano_acts();Cs=[];seen=set()
 for k,C in all_C():
  if k in seen:continue
  Cs.append((k,C));xs=list(bits(k))
  for g in G:seen.add(mask(g[x] for x in xs))
 assert len(seen)==sum(1 for _ in all_C())
 bestN=1000;ob=[]
 for tag,B in [('Fano',L),('dual_Fano',W)]:
  total=0;bad=0;cnt=Counter()
  for k,R in Cs:
   C=rep(x for x in range(128) if all(not ip(x,w) for w in R))
   A=list(legal(B,C));total+=len(A)
   H=solve(A)
   if H is None:continue
   bad+=1;cnt[len(C)]+=1
   rng=Random(k);t=solve(A,rng,150)
   if t is not None and len(t)<len(H):H=t
   ob.append(dict(tag=tag,B=B,C=C,length=len(H),atoms=len(A),terms=H))
   if len(H)<bestN:
    bestN=len(H)
    print('improved',bestN,tag,B,C,'atoms',len(A),flush=True)
  print(tag,'orbits',len(Cs),'legal',total,'obstructed',bad,'by_C_dim',dict(cnt),flush=True)
 result=dict(relation_spaces=len(seen),orbits=len(Cs),obstructed=ob,best=min([x['length'] for x in ob],default=None))
 (P/'zero_packet_cp7_full_bank_result.json').write_text(json.dumps(result,indent=2)+'\n')
