#!/usr/bin/env python3
"""Read the D979 graph and rule out 16 by a validated local color cover."""
from pathlib import Path
import numpy as np,hashlib,json
from collections import Counter

def main():
 P=Path('scout-D979-DPS48-two-caps-adjacency.bin');Y=P.read_bytes()
 n=int.from_bytes(Y[:4],'little');d=(n+7)//8;assert len(Y)==4+n*d
 A=[int.from_bytes(Y[4+i*d:4+(i+1)*d],'little')for i in range(n)]
 assert max(A)<1<<n
 V=sorted(range(n),key=lambda j:(A[j].bit_count(),j))
 P0=(1<<n)-1;N=0;C=Counter();support=None
 for i in V:
  assert not (A[i]>>i&1)
  S=A[i]&P0;P0^=(1<<i)
  I=S;q=0;out=[]
  while I:
   q+=1;G=I;even=0
   while G:
    b=G&-G;j=b.bit_length()-1
    assert (A[j]>>i)&1
    assert not(A[j]&even)
    even|=b;I^=b;G&=~(A[j]|b)
   out.append(even)
  assert len(out)==q and sum(out)==S
  if q>N:support=i;N=q
  C[q]+=1
 assert P0==0
 assert sum(i.bit_count()for i in A)==2*515520
 assert N<15
 B=dict(source=P.name,sha256=hashlib.sha256(Y).hexdigest(),
     vertices=n,edges=515520,max_later_neighbor_coloring=N,histogram=sorted(C.items()),first_maximum_vertex=support,
     no_16_clique=True)
 f=Path('verify-D982-DPS48-binary-two-capped-modes-coloring.json');s=json.dumps(B,indent=2)+'\n';f.write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest(),B,flush=True)
if __name__=='__main__':main()
