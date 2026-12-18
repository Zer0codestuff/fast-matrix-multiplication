"""Recount the uniform B60 suffix using the surviving weighted transpose lanes."""
from pathlib import Path
import json
from sympy import Symbol,expand
P=Path(__file__).parent
d=Symbol('d');m=d-6;r=Symbol('r')
D=json.loads((P/'E20-BOUNDARY-COMPLETION-QM.json').read_text())
assert all(a in ('1','-1') and b in ('1','-1') for _,(a,b) in D['merges'])
U=D['counts'];pairs=U['merged_orbit_n0']+m*U['merged_orbit_n1']
lost=pairs+U['vanished_orbit_n0']+m*U['vanished_orbit_n1']
fill=7*m+37
adjoint_delta=(2*d-1)-lost
over=expand(fill+pairs+adjoint_delta)
assert over==d-17
old=7*(r+lost)-d**3+42*d**2+796*d-41
base=expand(old+over)
non=expand(old+4*d*d-16*d+18+over)
J=dict(pairs_need_one_add=pairs.expand().__str__(),cut_gates=str(fill),transpose_addition_delta=str(adjoint_delta.expand()),
       combined_change_from_E20_preserving_its_rank_in_the_formula=str(over),
       actual_rank='R_LITA(2d)-60d-3',linear_deferred=str(base),linear_non_deferred=str(non))
(P/'B60-BASE-UNIFORM-LEDGER.json').write_text(json.dumps(J,indent=2)+'\n')
print(J)
