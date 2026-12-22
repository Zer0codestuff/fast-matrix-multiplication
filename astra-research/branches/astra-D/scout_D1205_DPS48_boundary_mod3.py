#!/usr/bin/env python3
from pathlib import Path
import gzip,json,sys
from fractions import Fraction
from itertools import product
p=Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz')
q=Path('scout-D1201-DPS48-boundary-residual-slice-algebra.json')
i=int(sys.argv[1])if len(sys.argv)>1 else 0
a=int(sys.argv[2])if len(sys.argv)>2 else 0
D=json.loads(gzip.decompress(p.read_bytes()))[i]['residual']
J=json.loads(q.read_text())[i]['coordinate_chart']
K=list(range(3));K.insert(0,K.pop(a))
for k0 in product(*(J[k]for k in K)):
    x,y,z=[k0[K.index(k)]for k in range(3)]
    p=Fraction(D[x][y][z]);print(p.numerator*pow(p.denominator,-1,3)%3)
