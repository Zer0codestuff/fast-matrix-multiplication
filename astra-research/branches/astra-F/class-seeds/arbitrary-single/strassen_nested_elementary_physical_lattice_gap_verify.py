#!/usr/bin/env python3
"""Direct univariate-free exact witnesses for the 28-term gauge gap."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
from collections import Counter
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/'rank48-public'))
from rational_rank48_small_exchange import catalog
from audit_integrality import counts,target
from strassen_nested_robust_cyclic_algebra_utility import val
A={name:(w,z) for name,w,z in json.load(open(P/'strassen_nested_elementary_physical_lattice_gap_m0.json'))}
B={name:r[0] for name,*r in json.load(open(P/'strassen_nested_middle_leg_open_contractions_m0.json'))}
assert len(A)==len(B)==13 and A.keys()==B.keys()
O=[]
for name,T in catalog():
 if name not in A:continue
 U=[([Q(x)*2 if j//4==0 else Q(x) for j,x in enumerate(a)],b,[Q(x)/2 if j%4==0 else Q(x) for j,x in enumerate(c)]) for a,b,c in T]
 assert counts(U)==target()
 V=[sum(min(val(x) for x in A) for A in t) for t in U]
 assert V==A[name][0][3] and sum(x<0 for x in V)==28
 print(name,'all 4096 coefficients verified, valuations',dict(sorted(Counter(V).items())),flush=True)
 O.append((name,V))
assert len(O)==13
(P/'strassen_nested_elementary_physical_lattice_gap_verify_m0.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
