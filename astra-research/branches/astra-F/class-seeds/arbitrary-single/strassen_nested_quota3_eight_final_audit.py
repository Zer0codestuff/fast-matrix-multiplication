#!/usr/bin/env python3
"""Check all 498 dimension-five geometry orbits before declaring the q3,k8 closure."""
from pathlib import Path
import json
from collections import Counter
import strassen_nested_quota3_eight_coverage as C
from argparse import Namespace
C.main(Namespace(graphs=['110','225','3000','8000','last']))
P=Path('.')
J=json.loads((P/'strassen_nested_quota3_eight_coverage_latest.json').read_text())
D=J['orbits'];assert len(D)==498 and J['total']==95040
Q=Counter()
Open=[]
for i,t in D.items():
 for d in (1,2):
  if not t[f'closed_d{d}']:Open.append((i,d,t['weight']))
  else:Q[d]+=t['weight']
print('checked closure weights per occupancy',dict(Q))
if Open:
 print('NOT COMPLETE; remaining exact orbit keys',Open)
else:
 assert Q=={1:95040,2:95040}
 cert={'status':'all q3,k8 five-dimensional omission footprints closed','geometry_orbits':498,'weighted_footprints':95040,
       'closed_occupancies':2,'rectangle_dimension4_closure':'F87','prior_quotas':'F82/F84','evidence':D}
 (P/'strassen_nested_quota3_eight_final_audit.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
 print('COMPLETE: 95,040 out of 95,040 for both occupancies.')
