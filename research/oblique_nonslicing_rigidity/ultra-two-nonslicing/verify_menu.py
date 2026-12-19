"""Independent 165-entry menu provenance check, using a local rational catalogue snapshot."""
from pathlib import Path
from itertools import combinations_with_replacement
from math import prod
import json,hashlib
h=Path(__file__).parent;p=h.parent/'astra-six-composition/catalogues/perminov.json'
cat=json.loads(p.read_bytes());fees={tuple(a[:3]):a[3] for l in (h/'small_prices.tsv').read_text().splitlines() if (a:=list(map(int,l.split())))};assert set(fees)==set(combinations_with_replacement(range(1,10),3));groups={}
for q,v in fees.items():
 if q[0]==1:r=prod(q);group='ordinary outer product or matrix-vector product'
 elif q==(7,7,9):r=313;group='owner exact-verified Wells/A255 whole target, never a proper subcall of 7x7x9'
 else:r=cat['x'.join(map(str,q))]['ranks']['Q'];group='Perminov rational rank entry'
 assert r==v,(q,r,v);groups[group]=groups.get(group,0)+1
print(json.dumps(dict(source=str(p.name),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),groups=groups),indent=2))
