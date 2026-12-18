"""One integral 5→4 identity for all three C26 normalized boundary charts."""
from itertools import product
import json
from pathlib import Path
C=Path(__file__).resolve().parent
F=[((1,0),(1,0,0,0),(1,0,0,0)),((1,0),(0,1,0,0),(0,1,0,0)),((0,1),(0,0,1,0),(0,0,1,0)),((0,1),(-1,-2,-1,0),(0,0,0,1)),((1,-1),(0,0,0,1),(1,-1,0,0))]
G=[((1,0),(1,1,0,0),(2,-1,0,0)),((0,1),(0,0,1,0),(0,0,1,-1)),((0,1),(-1,-2,0,0),(1,-1,0,1)),((1,-1),(-1,-2,0,1),(1,-1,0,0))]
for i,j,k in product(range(2),range(4),range(4)):
 assert sum(a[i]*b[j]*c[k] for a,b,c in F)==sum(a[i]*b[j]*c[k] for a,b,c in G)
V=json.loads((C/'C-FMM-33-localization-pencils-k3.json').read_text());assert len(V)==3
for q in V:
 X,Y,Z=[[[int(a) for a in b] for b in A] for A in q['coordinates']];assert tuple(zip(X,Y,Z))==tuple(tuple(list(f) for f in r) for r in F)
(C/'C-FMM-33-integral-pencil.json').write_text(json.dumps(dict(old=F,new=G,sites=[x['site'] for x in V],exact_coefficients=32),indent=2)+'\n')
print('all three normalized sites use the same integral identity; 32 exact coefficients')
