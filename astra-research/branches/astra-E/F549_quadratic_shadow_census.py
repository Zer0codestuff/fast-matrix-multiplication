"""Exact finite monomial shadow census for the six/seven quadratic cases in F548."""
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import json
from pathlib import Path
V=list(range(5));M=list(combinations_with_replacement(V,2));PI=list(permutations(V))
out={}
for n,bound in ((6,20),(7,23)):
 C=Counter(); representatives={}
 for J in combinations(M,n):
  m=len({tuple(sorted((*u,k))) for u in J for k in V})
  if m>bound:continue
  j=min(tuple(sorted(tuple(sorted((s[a],s[b]))) for a,b in J)) for s in PI)
  C[(m,j)]+=1
 assert min(m for m,j in C)==(19 if n==6 else 22)
 for (m,j),v in sorted(C.items()):
  star=max(sum(i in a for a in j) for i in V)
  if n==6 or m==22:assert star==5
  representatives[str(j)]=dict(shadow=m,orbit_size=v,star=star)
 out[n]=dict(all_sets=5005 if n==6 else 6435,small=sum(C.values()),records=representatives)
 print(n,[(m,sum(v for (a,j),v in C.items() if a==m)) for m in sorted(set(m for m,j in C))],len(C))
Path('F549-small-quadratic-shadow-census.json').write_text(json.dumps(out,indent=2)+'\n')
