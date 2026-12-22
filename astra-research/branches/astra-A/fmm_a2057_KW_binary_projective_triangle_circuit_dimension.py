"""Exact triangle-code ranks on binary PG(2) and PG(3), for quotient
sieves with no productive ray. No geometric approximation."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def main():
 R=[]
 for d in [3,4]:
  rays=list(range(1,1<<d))
  T=[(1<<(i-1))^(1<<(j-1))^(1<<((i^j)-1))for i,j in combinations(rays,2)if i^j>j]
  P={}
  for k in range(d,len(rays)+1):
   C=Counter()
   for S in combinations(rays,k):
    if rank(S)!=d:continue
    D=sum(1<<(x-1)for x in S)
    cap=rank([t for t in T if t&D==t]);gap=k-d-cap
    C[gap]+=1
   P[k]=dict(histogram=dict(sorted(C.items())),max_gap=max(C)if C else None)
  R.append(dict(d=d,stats=P))
  print(d,P,flush=True)
 with Path('FMM-A2057-KW-binary-projective-triangle-dimension-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
