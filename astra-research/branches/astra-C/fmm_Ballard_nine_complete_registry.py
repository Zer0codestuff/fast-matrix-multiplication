"""Audit coverage by case IDs; cross-check both raw modular scan files."""
from pathlib import Path
from math import comb
import json
L=lambda q:json.loads(Path(q).read_text())
S=L('C-FMM-392-Ballard-nine-verified-coverage.json')
A=L('C-FMM-408-Ballard-273-full-koszul-independent-audit.json')
B=L('C-FMM-409-Ballard-352-full-koszul-independent-audit.json')
assert {tuple(A['ids']),tuple(B['ids'])}=={tuple(x['ids']) for x in S['survivors']}
assert A['koszul_rank']==45 and B['koszul_rank']==46
assert all(v['proved'] for v in A['audit']+B['audit'])
assert set(x['side'] for x in A['audit'])=={'left','right'}
assert [x for x in B['audit'] if x.get('rank_zero_only')]==[B['audit'][1]]
assert B['audit'][1]['side']=='right' and B['audit'][0]['side']=='left'
U={tuple(x['ids']) for x in L('C-FMM-255-Ballard-nine-Koszul-survivors.json')['survivors']}
def ids(mask):return tuple(j for j in range(23) if mask>>j&1)
def file(fn):
 out=[]
 for l in Path(fn).read_text().splitlines():
    k,mask,*rest=map(int,l.split())
    if k==9:out.append(ids(mask))
 return set(out)
K=file('C-FMM-246-Ballard-nine-fast-Koszul.txt')
I=file('C-FMM-223-Ballard-matroid-corank-four-to-nine.txt')
assert K==U and len(K)==1398 and K<=I and len(I)==194927
S['phase_counts']=dict(all_subsets=comb(23,9),after_hereditary_and_flattening_cyclic_reps=len(I),koszul_closed_reps=len(I)-len(K),
                       further_exact_reps=len(K),all_lower_minimal_up_to=9)
S['verified_by_method']['complete_Koszul_image_overapprox_rankone']=2
S['union']+=2;S['left']=0;S['case_ids']={};S['survivors']=[];S['actual_nine_subsums_left']=0
S['verified_claim_only']='All 817190 ninefold subsums of this fixed Ballard rank-23 seed have rank nine in characteristic zero; this does not exclude global rank-22 or recompressions of ten or more.'
assert S['union']==len(U)==1398
S['final_audits']={'273':'C-FMM-408-Ballard-273-full-koszul-independent-audit.json','352':'C-FMM-409-Ballard-352-full-koszul-independent-audit.json'}
Path('C-FMM-413-Ballard-nine-complete-verified-registry.json').write_text(json.dumps(S,indent=2))
print(S['phase_counts'],S['left'])
