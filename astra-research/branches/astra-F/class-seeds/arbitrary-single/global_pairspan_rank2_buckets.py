#!/usr/bin/env python3
"""Rank-two differences of two members of the 48-frame, and their external dyad buckets."""
from pairframe_isotopies import *
def main():
 h=json.loads((H/'global_pairspan_switches.json').read_text())[0]
 A,B,C=frame(h)
 def mat(a,b):return sum(b<<(16*i) for i in bits(a))
 D=[mat(a,b) for a,b in zip(A,B)]
 E={}
 for i,x in enumerate(D[:47]):
  z=1<<i
  while x:
   k=x.bit_length()-1
   if k not in E:E[k]=(x,z);break
   u,v=E[k];x^=u;z^=v
  assert x
 def quo(x):
  z=0
  for k in sorted(E,reverse=True):
   if x>>k&1:u,v=E[k];x^=u;z^=v
  return x,z
 def split(D):
  B=next(((D>>(16*j))&65535 for j in range(16) if (D>>(16*j))&65535),0)
  V=[(D>>(16*j))&65535 for j in range(16)]
  if not B or any(x not in (0,B) for x in V):return False
  return True
 G={}
 for i,j in combinations(range(48),2):
  x,y=A[i],A[j];z,t=B[i],B[j];u=D[i]^D[j]
  assert not split(u)
  for a,b in product((x,y,x^y),(z,t,z^t)):
   if not split(u^mat(a,b)):continue
   q,k=quo(mat(a,b))
   if not q:continue
   G.setdefault(q,set()).add((a,b,k))
 C=Counter(map(len,G.values()))
 print('frame rank2 pair-difference external buckets',dict(C),flush=True)
 V=[sorted(g) for g in G.values() if len(g)>=3]
 (H/'global_pairspan_rank2_buckets.json').write_text(json.dumps({'counts':C,'at_least_three':V,'all_buckets':[[q,sorted(g)] for q,g in sorted(G.items())]},separators=(',',':'))+'\n')
if __name__=='__main__':main()
