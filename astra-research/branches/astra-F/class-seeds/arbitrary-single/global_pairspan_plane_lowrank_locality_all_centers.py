#!/usr/bin/env python3
"""Exhaust low-rank three-coset locality when an opposite sum is rank two."""
from global_pairspan_plane_circuits import *
from functools import lru_cache

def low(x):
    return x if x.bit_count()<=24 else x^((1<<48)-1)
def main():
 G0=json.loads((H/'global_pairspan_rank2_complete.json').read_text())
 G=dict(G0['all_buckets'])
 F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
 P0={a:b for a,b in zip(A,B)};P1={b:a for a,b in zip(A,B)}
 def mat(a,b):return sum(b<<(16*i) for i in bits(a))
 D=[mat(a,b) for a,b in zip(A,B)];W={}
 for i,x in enumerate(D[:47]):
  z=1<<i
  while x:
   k=x.bit_length()-1
   if k not in W:W[k]=(x,z);break
   y,u=W[k];x^=y;z^=u
  assert x
 J=sorted(W,reverse=True)
 @lru_cache(maxsize=250000)
 def quo(a,b):
  x=mat(a,b);z=0
  for k in J:
   if x>>k&1:u,v=W[k];x^=u;z^=v
  return x,z
 def spans(z):
  rr=[(z>>(16*i))&65535 for i in range(16)]
  bb=list(system_cols(rr).values())
  aa=list(system_cols([sum(((x>>j)&1)<<i for i,x in enumerate(rr)) for j in range(16)]).values())
  assert len(aa)==len(bb)
  return aa,bb
 def dyad(z):
  R=[(z>>(16*i))&65535 for i in range(16)];V=set(R)-{0}
  if len(V)!=1:return None
  a=sum(1<<j for j,x in enumerate(R) if x);return a,next(iter(V))
 K={}
 for q,r in (tuple(map(int,l.split())) for l in (H/'all_pairspan_rank2_AT47_verified.log').read_text().splitlines()[2:]):
  z=xor_words(D[i] for i in bits(q))
  a,b=spans(z)
  A0={xor_words(x for i,x in enumerate(a) if k>>i&1) for k in range(1<<r)}
  B0={xor_words(x for i,x in enumerate(b) if k>>i&1) for k in range(1<<r)}
  assert len(a)==r
  K[q]=(r,z,A0,B0)
 # All iso/framed orbit reps for rank-low target w under AT47-centre stabilizer.
 Fs=json.loads((H/'global_pairframe_switch_isotopies.json').read_text())
 perm=[v[4:] for r in Fs['frames']['AT47']['orientations'].values() for v in r['maps'] if v[4:][47]==47]
 assert len(perm)==12
 seen=set();reps=[]
 for w in sorted(K):
  if w in seen:continue
  L=list(bits(w));seen.update(sum(1<<p[j] for j in L) for p in perm);reps.append(w)
 assert seen==set(K)
 count=Counter();hist=Counter();best=0;worst=[];used=set()
 @lru_cache(maxsize=100000)
 def bucket(q,a,b,k):
  T=G.get(q)
  if T is not None:return T
  T=[(a,b,k)]
  for x,y in [(a,b^P0.get(a,0)),(a^P1.get(b,0),b)]:
   if x and y:
    v,z=quo(x,y);assert v==q
    if (x,y,z) not in T:T.append((x,y,z))
  return T
 def check(w,V):
  nonlocal best
  key=w,tuple(sorted(V))
  if key in used:return
  used.add(key);count['triples']+=1
  L=[sorted({k^u for p,r,k in bucket(q,a,b,u) if (w^k^u) in K}) for q,u,a,b in V]
  U=low(w)
  for l in L:
   assert l and l[0]==0
   for z in l:U|=low(z)
  p=U.bit_count();hist['raw',p]+=1
  if p<=7:return
  count['raw_violate']+=1
  # Enumerate coherent rectangles that contain the anchored triple only.
  V0=[[(0,)+s for k in range(len(T)) for s in combinations(T[1:],k)] for T in L]
  for a,b,c in product(*V0):
   if any((w^x^y^z) not in K for x,y,z in product(a,b,c)):continue
   u=low(w)
   for z in a+b+c:u|=low(z)
   d=u.bit_count()
   if d<=7:continue
   count['coherent_violate']+=1
   if d>best:best=d;worst.clear()
   if d==best and len(worst)<100:worst.append((w,V,a,b,c,u))
 for w in reps:
  r,z,A0,B0=K[w]
  for q,I in G.items():
   for a,b,k in I:
    if r==2 and a not in A0 and b not in B0:continue
    M=z^mat(a,b);AA,BB=spans(M)
    if len(AA)!=2:continue
    V=(q,k,a,b)
    for x,y in product((*AA,AA[0]^AA[1]),(*BB,BB[0]^BB[1])):
     F=dyad(M^mat(x,y))
     if F is None or (x,y)>F:continue
     p,f=quo(x,y);t,g=quo(*F)
     if not p or not t or p==t or p==q or t==q:continue
     assert p^t^q==0
     check(w,(V,(p,f,x,y),(t,g,*F)))
 out={'rank_le2_reps':len(reps),'counts':count,'raw_hist':[(e,k,v) for (e,k),v in sorted(hist.items())],'max_coherent_over7':best,'witnesses':worst}
 (H/'global_pairspan_plane_lowrank_locality_all_centers.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print(len(reps),dict(count),'max over seven',best,'raw',out['raw_hist'],flush=True)
if __name__=='__main__':main()
