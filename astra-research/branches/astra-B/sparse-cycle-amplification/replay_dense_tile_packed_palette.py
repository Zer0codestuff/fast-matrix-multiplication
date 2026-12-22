#!/usr/bin/env python3
"""Packed signed integers, noncontiguous palette masks, special sheet wrap."""
from collections import Counter
from itertools import product
import random,json
from pathlib import Path
rt=Path(__file__).parent
src=(rt/'replay_dense_tile_periodic_cover.py').read_text(); ns={}
exec(src[:src.index('def fixture(')],ns)
L=3;d=2;w=3;D=2;G=16;J=4;p=2;B=2**L;H=2;r=(2*w*H*H).bit_length()
assert r==5
C=(1<<r)-1;ALL=(1<<(J*r))-1
eligible,groups,bad,classes,in_group,routes=ns['tile_setup'](L,d,w,D)
rng=random.Random(61610501);s=Counter()
palette=[{(a,b):tuple(rng.sample(range(D),D)) for a,b in product(range(B),repeat=2)} for c0 in range(p)]
assert any(palette[0][q]!=palette[1][q] for q in palette[0])
chi=tuple((j//2+j//4+j%2)%2 for j in range(G))
A={(a,tag,l,g):rng.randrange(-H,H+1) for a,tag,l,g in product(range(B),range(D),range(w),range(G))}
F={(a,tag,l,g):rng.randrange(-H,H+1) for a,tag,l,g in product(range(B),range(D),range(w),range(G))}
def pack(V):return sum((a&C)<<(i*r) for i,a in enumerate(V))
def unpack(x):return [(x>>(i*r))&C for i in range(J)]
def centered(x):return x if x<1<<(r-1) else x-(1<<r)
def add(*V):return pack(sum(t) for t in zip(*(unpack(v) for v in V))) if V else 0
def sc(c,x):return pack(c*t for t in unpack(x))
def naive_product(x,y):return pack(a*b for a,b in zip(unpack(x),unpack(y)))
# Lookup decomposition permits breaking inside a residue; product is in a direct product ring.
step=3
look={}
for a,b in product(range(0,J*r,step),repeat=2):
 mask_a=(1<<min(step,J*r-a))-1;mask_b=(1<<min(step,J*r-b))-1
 for u,v in product(range(mask_a+1),range(mask_b+1)):look[a,b,u,v]=naive_product(u<<a,v<<b)
def mul(x,y):
 if not x or not y:return 0
 xa=[(a,(x>>a)&7) for a in range(0,J*r,step) if (x>>a)&7];ya=[(a,(y>>a)&7) for a in range(0,J*r,step) if (y>>a)&7]
 v=add(*(look[a,b,u,v] for (a,u),(b,v) in product(xa,ya)))
 assert v==naive_product(x,y);s['chunk_products_verified']+=1
 return v

def data(X,a,tag,l,j):return pack(X[a,tag,l,j*J+h] for h in range(J))
output={};mutant={}
for j in range(G//J):
 for c in range(p):
  wordmask=pack(C if chi[j*J+h]==c else 0 for h in range(J))
  assert wordmask not in (0,ALL)
  def aa(a,i,l):return data(A,a,i,l,j)&wordmask
  def bb(a,i,l):
   x=data(F,a,i,l,j);z=data(F,a,i,l,(j+1)%(G//J));h=(x>>r)|((z&C)<<((J-1)*r))
   return h&wordmask
  def bad_bb(a,i,l):
   x=data(F,a,i,l,j)&wordmask;z=data(F,a,i,l,(j+1)%(G//J))&wordmask;h=(x>>r)|((z&C)<<((J-1)*r))
   return h&wordmask
  sig=lambda a,b,i:palette[c][a,b][i]
  bank={(a,b,i,q,l,t):mul(aa(a,i,l),bb(b,q,t)) for a,b,i,q,l,t in product(range(B),range(B),range(D),range(D),range(w),range(w)) if a^b in eligible}
  def claim(a,b,i,y):
   key=(j,a,b,i);assert y&~wordmask==0;assert output.get(key,0)&y==0;output[key]=output.get(key,0)|y
   q=sig(a,b,i)
   yc=add(*(mul(aa(a,i,l),bad_bb(b,q,l)) for l in range(w)))
   mutant[key]=mutant.get(key,0)|yc
  for (a,b),i in product(bad,range(D)):
   q=sig(a,b,i);claim(a,b,i,add(*(mul(aa(a,i,l),bb(b,q,l)) for l in range(w))))
  for (left,right),tag in product(groups,range(D)):
   Av=[tuple(aa(a,tag,l) for l in range(w)) for a in left];Q=[sig(a,b,tag) for a,b in zip(left,right)];Bv=[tuple(bb(b,q,l) for l in range(w)) for b,q in zip(right,Q)]
   S={}
   for l,gc in enumerate(classes):
    for pts in gc.values():S[l,tuple(pts)]=mul(add(*(Av[n][l] for n in pts)),add(*(Bv[n][l] for n in pts)))
   for i,(pa,pb,co) in enumerate(routes):
    y=[S[l,in_group[l][i]] for l in range(w-1)]
    y.append(sc(-1,mul(add(*(sc(v,Av[a][l]) for a,l,v in pa)),add(*(sc(v,Bv[b][t]) for b,t,v in pb)))))
    y.extend(sc(mu,bank[left[a],right[b],tag,Q[b],l,t]) for (a,b,l,t),mu in co.items())
    claim(left[i],right[i],tag,add(*y));s['private_signed_word_components']+=sum(chi[j*J+h]==c for h in range(J))
for j,a,b,i in product(range(G//J),range(B),range(B),range(D)):
 key=(j,a,b,i);y=unpack(output[key]);mut=unpack(mutant[key]);s['packed_outputs']+=1
 for k,v in enumerate(y):
  g=j*J+k;q=palette[chi[g]][a,b][i];η=(g+1)%G
  dot=sum(A[a,i,l,g]*F[b,q,l,η] for l in range(w))
  assert centered(v)==dot
  s['wrong_mask_before_shift']+=centered(mut[k])!=dot
  s['validated_scalar_outputs']+=1;s['wrap_scalar_outputs']+=η==0
assert s['wrong_mask_before_shift']>0
(rt/'DENSE-TILE-PACKED-PALETTE-EXACT-INTEGER-REPLAY.json').write_text(json.dumps(s,indent=2)+'\n');print(s)
