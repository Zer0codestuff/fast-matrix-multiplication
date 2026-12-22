"""Audit projected Koszul leading terms, and one deleted corner, over any field."""
from itertools import combinations
from pathlib import Path
from math import comb
import json

def main():
 R=[]
 for a in range(2,7):
  for b in range(2,7):
    q=a+b-1;U=tuple(range(1,q+1));out={}
    def key(P,i):return tuple(-z for z in P[:i])+(-q-1,)
    lost=[];entries=0
    for S in combinations(U,a-1):
      co=[z for z in U if z not in S]
      assert len(co)==b
      for j,z in enumerate(co,1):
        lead=tuple(sorted((*S,z)));i=lead.index(z)+1
        assert z==i+j-1 and (lead,i)not in out
        out[lead,i]=(S,j)
        if i==a and j==1:lost.append((lead,i))
        for l in range(1,a+1):
            z1=l+j-1
            if z1 in S:continue
            entries+=1;P=tuple(sorted((*S,z1)))
            assert (P,l)==(lead,i) or key(P,l)<key(lead,i)
    assert len(out)==a*comb(q,a)==b*comb(q,a-1)==q*comb(q-1,a-1)
    assert lost==[(tuple(range(1,a+1)),a)]
    R.append(dict(a=a,b=b,q=q,size=len(out),offdiag_and_diag=entries,unique_lost_pivot=[list(lost[0][0]),lost[0][1]]))
 with Path('FMM-A1575-F701-antidiagonal-replay-result.json').open('x')as file:json.dump(R,file,indent=2)
 print(len(R),sum(x['size']for x in R),sum(x['offdiag_and_diag']for x in R))
if __name__=='__main__':main()
