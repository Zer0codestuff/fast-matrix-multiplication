#!/usr/bin/env python3
"""Check all combinatorial support-rank inputs of the six-term packet barrier."""
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
from collections import defaultdict,Counter
import json,hashlib
import numpy as np
from verify_D873_DPS48_full_tangent import mod
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
def main():
 P=Path('D1061-macro6.out');Z=defaultdict(set)
 for line in P.open():
  a,k,mask=map(int,line.split());assert mask.bit_count()==k
  Z[mask].add(a)
 hit={k:Counter(len(z)for m,z in Z.items()if m.bit_count()==k)for k in range(3,7)}
 assert all(max(v)==1 for k,v in hit.items()if k<5)
 assert max(hit[5])==2 and max(hit[6])==3
 def D(q,a,s):
   h=[1<<i for i in range(48)if q>>i&1]
   return next((sum(S)for S in combinations(h,s)if a not in Z.get(sum(S),())),None)
 cert=[]
 for h,A in Z.items():
  n=h.bit_count();f=len(A)
  if n<5 or f<2:continue
  deg=5 if f==3 else 4
  w={a:D(h,a,deg)for a in A}
  assert all(w.values())
  cert.append([h,deg,w])
 T,_=standard()
 dims={k:sorted({tuple(mod(T[list(q),a]%251,251).rank()for a in range(3))
    for q in combinations(range(7),k)})for k in range(1,5)}
 occ=[];weakmax=0
 for n in range(2,7):
  for k in range(2,min(n,4)+1):
   for occ0 in combinations_with_replacement(range(1,5),k):
    if sum(occ0)!=n:continue
    worst=1000
    for v in product(*(dims[m]for m in occ0)):
      full=sum(sum(z)for z in v)
      for a in range(3):
       p=sorted(z[a]for z in v)
       worst=min(worst,full-sum(p[:-2]))
    assert worst>=2*n+2
    occ.append((n,occ0,worst))
 f=Path('verify-D1100-DPS48-six-term-refactor-barrier.json')
 s=json.dumps(dict(dimensions_strassen_subsets=dims,partitions=occ,cohort_witnesses=cert,
                   source_sha=hashlib.sha256(P.read_bytes()).hexdigest()),separators=(',',':'))+'\n'
 f.write_text(s);print('flags',len(cert),'partitions',len(occ),'ledger',hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
