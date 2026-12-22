#!/usr/bin/env python3
"""Verify rational feasible profile and dual for the finite relaxation."""
import json
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
rt=Path(__file__).parent
db=json.loads((rt/'FANO-PROJECTED-ENTROPY-ORBIT-INEQUALITIES.json').read_text())
x={"0":F(0),"L":F(1),"h105":F(3,4),"h21845":F(1),
   "h23205":F(7,8),"h5":F(5,8),"h85":F(7,8),"h9":F(3,8)}
check=lambda W:sum(F(c)*x[k] for k,c in W)
for group in ('shannon','ZY'):
 for v,_ in db[group]:assert check(v)>=0
D=[
 (F(1,4),(('L',-1),('h5',1),('h9',1))),
 (F(3,8),(('h105',-1),('h9',2))),
 (F(1,4),(('h105',2),('h23205',-1),('h5',-1))),
 (F(1,8),(('L',-1),('h105',-1),('h23205',2))),
]
A=Counter()
for w,d in D:
 assert any(dict(d)==dict(a) for a,b in db['shannon'])
 assert check(d)==0
 for k,c in d:A[k]+=w*c
assert A['L']==F(-3,8) and A[db["objective"]]==1
assert all(not t for a,t in A.items() if a not in ['L',db['objective']])
print("PASS",len(db['shannon']),len(db['ZY']),'h=3/8 exact dual and primal')
