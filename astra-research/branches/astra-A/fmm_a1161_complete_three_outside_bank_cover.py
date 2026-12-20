"""Combine the independent exact coverage of all three-outside allocations."""
import json
from pathlib import Path
def read(name):return json.load(open(name))
Z=read('FMM-A1111-expanded-cross-packet-bank-1.json')
a=read('FMM-A1143-independent-all-two-outside-cover.json')
b=read('FMM-A1147-rank17-one-missing-slice-subflats.json')
c=read('FMM-A1153-fast-spare-two-missing-slices-1.json')
d=read('FMM-A1154-nested-rank17-spare-parents.json')
e=read('FMM-A1153-fast-three-missing-slices-1.json')
f=read('FMM-A1159-independent-all-three-slope-modular-cover.json')
g=read('FMM-A1160-independent-all-three-spare-quotient-cover.json')
assert all(y['helpers']==Z['helpers']for y in (a,b,c,d,e,f,g))
assert a['verified'] and a['minimum_outside_dyads']==3
assert b['complete'] and b['found']==0
assert c['full_coverage'] and d['full_coverage'] and c['counts']['larger_parent_18']==2
assert g['verified'] and (g['bulk_cases'],g['nested_cases'])==(c['found'],d['found'])==(68,45)
assert e['full_coverage'] and e['found']==3615
assert e['counts']['larger_parent_18']==303 and e['counts']['larger_parent_19']==29
assert f['all_verified'] and f['verified_cases']==e['found']
assert Z['target']==20 and len(Z['bank'])==43
out=dict(helpers=Z['helpers'],side=1,field='Q and C',target_terms=20,bank_dyads=43,minimum_outside_dyads=4,
         rank17_missing_one_cases=0,rank17_missing_two_bulk_cases=68,rank17_missing_two_nested_cases=45,
         rank17_missing_three_cases=3615,rank6_quotient_closures=c['total_modular_closures'],rank7_quotient_closures=e['total_modular_closures'],
         all_three_cases_independent=True)
with Path('FMM-A1161-complete-three-outside-bank-obstruction.json').open('x')as file:json.dump(out,file,indent=2);file.write(chr(10))
print(out,flush=True)
