from itertools import combinations,combinations_with_replacement
from pathlib import Path
import json
V=range(5)
quadratics=list(combinations_with_replacement(V,2))
Y=[]
for e,b in ((6,20),(7,23)):
 for J0 in combinations(quadratics,e):
  J=set(J0)
  h=len({tuple(sorted((*u,k))) for u in J for k in V})
  if h>b:continue
  if all(tuple(sorted(t[:i]+(k,)+t[i+1:])) in J for t in J for i in range(2) for k in range(t[i])):
   Y.append(dict(dim=e,shadow=h,support=J0))
assert { (x['dim'],x['shadow']) for x in Y }=={(6,19),(7,22),(7,23)} and len(Y)==3
Path('F552-borel-shadow-exact-census.json').write_text(json.dumps(Y,indent=2)+'\n')
print(Y)
