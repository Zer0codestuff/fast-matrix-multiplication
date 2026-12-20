"""Assemble the counted exact residual profiles and independently verified exclusions."""
from pathlib import Path
import json
E=json.load(open('FMM-A1046-verified-exterior-profile-blocks.json'))
F=json.load(open('FMM-A1014-independent-invisible-exterior-A1041.json'))
G=json.load(open('FMM-A1040-independent-projection-geometry-first.json'))
R=Path('FMM-A1038-three-external-capacity-atlas.log').read_text().splitlines()
H=(17,236,243,244,249)
assert 'complete 144920 solutions 74' in R[-1]
V={tuple(map(int,t.split()[1:]))for t in R if t.startswith('CAPACITY ')}
assert len(V)==74
B0={tuple(t['profile'])for t in E if t['verified']and tuple(t['helpers'])==H}
B1={tuple(t['profile'])for t in F if t['verified']and tuple(t['helpers'])==H}
assert len(B0)==4 and len(B1)==72 and not V-B0-B1 and len(V&B0)==2
assert G['independently_checked_saturation_clauses']==254 and G['projected_rank_witnesses']==1477
assert 'closed 90899' in Path('FMM-A986-two-external-independent-cover-first-summary.log').read_text()
result=dict(helpers=H,rank_target=18,axis=1,field=['Q','C'],
            excluded_max_outside=3,mandatory_new_factor_products=4,
            capacities_after_two_exact_blocks=len(V),atlas_geometry_exclusions=len(B1),
            outlier_branch_exclusions=len(V&B0),preblocked_profiles=len(B0-V),geometry=G)
with Path('FMM-A1048-complete-three-external-certificate.json').open('x')as file:
    json.dump(result,file,indent=2);file.write('\n')
print(result,flush=True)
