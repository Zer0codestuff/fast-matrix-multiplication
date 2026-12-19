"""Stream independent certificate inputs; cross-check coverage against E99 critical masks."""
from pathlib import Path
from collections import Counter
from E80_smirnov_336_exact_flip import native
import mmap,json,re
p=Path(__file__).parent
r=re.compile(rb'\{\s*"ids":\s*\[([^]]+)\],\s*"span":\s*\[([^]]+)\]\s*\}')
def main():
 q,T,_=native(22);D=[len(T[0][j])for j in (1,2,3)];N=816816;Z=Counter()
 with open(p/'F87-SMIRNOV-NINE-independent-replay-input.txt','w') as f0,open(p/'E99-SMIRNOV-336-ALL-DEFICIENT-THROUGH-9.json','rb') as f1,open(p/'F39-SMIRNOV-NINE-PACKET-CENSUS.json','rb') as f2:
  L=lambda x:f0.write(' '.join(map(str,x))+'\n')
  L([*D,len(T),N]);
  for w,*A in T:L([w.numerator,w.denominator,*(x for V in A for x in V)])
  E=mmap.mmap(f1.fileno(),0,access=mmap.ACCESS_READ);S=mmap.mmap(f2.fileno(),0,access=mmap.ACCESS_READ);x=S.find(b'{"ids":');previous=()
  for E0 in r.finditer(E):
   I=list(map(int,E0[1].split(b',')))
   if len(I)!=9:continue
   assert tuple(I)>previous;previous=tuple(I);t=S.find(b'}',x)+1;C=json.loads(S[x:t]);assert I==C['ids'];x=S.find(b'{"ids":',t)
   z=C['status'];Z[z]+=1
   if z=='noncommuting':L([0,*I,*C['modes'],*(i for u in C['coords'] for i in u),*C['slice'],*C['minor']])
   elif z=='singular':L([1,*I,*C['modes'],*(i for u in C['coords'] for i in u),*(sum(1<<k for k in u)for u in C['omits'])])
   elif z=='Koszul':L([2,*I,*map(int,E0[2].split(b',')),C['mode'],C['wedge'],C['minor_rank'],C['factor_rank']])
   else:raise ValueError(z)
  assert x<0 and sum(Z.values())==N
  print(Z,flush=True)
if __name__=='__main__':main()
