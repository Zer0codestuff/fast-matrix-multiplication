from pathlib import Path
import json
from e12_cube_multigate_sat import basis,convert
def C(v):return abs(sum(x*31**i for i,x in enumerate(v)))
D=json.loads(Path('E12-STEINER-ONE-ARC.json').read_text())
U={C(x) for x in basis()};print(len(U),*sorted(U));print(len(D))
for x in D:
 G={C(convert(a)) for a in x['targets']};H={C(convert(q)) for a,b,v in x['edges'] for q in (a,b)}-G-U-{0};assert len(G)==8 and len(H)==7
 print(len(G),len(H),*sorted(G),*sorted(H))
