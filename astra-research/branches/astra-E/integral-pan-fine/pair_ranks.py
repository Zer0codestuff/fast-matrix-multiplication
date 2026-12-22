#!/usr/bin/env python3
from coupled_tangent import source
from itertools import combinations
from triple_koszul import reduce
from fractions import Fraction
import json
T,d=source(1)
for a,b in combinations(range(3),2):
 q=[{i*d+j:x*y for i,x in W[a].items()for j,y in W[b].items()}for W in T]
 r=len(reduce(q,d*d,101));assert r==7
 print(json.dumps(dict(pair=(a,b),rank=r,prime=101)))
