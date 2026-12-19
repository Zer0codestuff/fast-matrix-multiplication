#!/usr/bin/env python3
"""Complete nontrivial rank-one coset buckets outside the paired frame."""
from pairframe_isotopies import *
def main():
 h=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(h)
 def mat(a,b):return sum(b<<(16*i) for i in bits(a))
 D=[mat(a,b) for a,b in zip(A,B)]
 Ds=set(D);P0={a:b for a,b in zip(A,B)};P1={b:a for a,b in zip(A,B)}
 assert len(P0)==len(P1)==48
 G0={}
 for i,x in enumerate(D[:47]):
  z=1<<i
  while x:
   k=x.bit_length()-1
   if k not in G0:G0[k]=(x,z);break
   u,v=G0[k];x^=u;z^=v
  assert x
 def quo(x):
  z=0
  for k in sorted(G0,reverse=True):
   if x>>k&1:u,v=G0[k];x^=u;z^=v
  return x,z
 def split(D):
  B=next(((D>>(16*j))&65535 for j in range(16) if (D>>(16*j))&65535),0)
  V=[(D>>(16*j))&65535 for j in range(16)]
  return (sum(1<<j for j,x in enumerate(V) if x),B) if B and all(x in (0,B) for x in V) else None
 lines=(H/'all_pairspan_rank2_AT47_verified.log').read_text().splitlines();head,x,*L=lines
 stats=x.split();assert int(stats[2])<int(stats[4])
 Z=[tuple(map(int,l.split())) for l in L]
 assert len({q for q,r in Z})==len(Z)
 assert Counter(r for q,r in Z)=={0:int(stats[6]),1:int(stats[8]),2:int(stats[10])}
 G={};hist=Counter()
 for q,r in Z:
  u=xor_words(D[j] for j in bits(q))
  if r==0:assert not u;continue
  if r==1:assert u in Ds;continue
  R=[(u>>(16*j))&65535 for j in range(16)]
  V=list(system_cols(R).values())
  U=list(system_cols([sum((v>>j&1)<<i for i,v in enumerate(R)) for j in range(16)]).values())
  assert len(U)==len(V)==2
  hist[min(q.bit_count(),48-q.bit_count())]+=1
  for a,b in product((*U,U[0]^U[1]),(*V,V[0]^V[1])):
   h=mat(a,b)
   if not split(u^h):continue
   v,k=quo(h)
   if v:G.setdefault(v,set()).add((a,b,k))
 initial=dict(Counter(map(len,G.values())))
 for q,L in G.items():
  g=set(L)
  for a,b,k in L:
   for x,y in [(a,b^P0.get(a,0)),(a^P1.get(b,0),b)]:
    if x and y:
     v,u=quo(mat(x,y));assert q==v
     g.add((x,y,u))
  G[q]=g
 final=dict(Counter(map(len,G.values())))
 print('rank-two support histogram',sorted(hist.items()),'rank2 buckets',initial,'with rank1 adjacencies',final,flush=True)
 V={'rank2':int(stats[10]),'rank2_support_histogram':sorted(hist.items()),'initial_counts':initial,'counts':final,'at_least_three':[sorted(g) for g in G.values() if len(g)>=3],'all_buckets':[[q,sorted(g)] for q,g in sorted(G.items())]}
 (H/'global_pairspan_rank2_complete.json').write_text(json.dumps(V,separators=(',',':'))+'\n')
if __name__=='__main__':main()
