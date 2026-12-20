#!/usr/bin/env python3
"""Replay the two sharpest spectral inequalities with exact intervals."""
from exact_exponents import H,certify
from fractions import Fraction as F
import json

S=[('Strassen × Smirnov3',6,140,36,12,1,2,F(517,200)),
   ('Smirnov3 tensor square',3,20,9,6,2,2,F(25853,10000))]
R=[]
for a in S:
    z=certify(*a)
    assert z is not None
    R.append(z)
    print(z,flush=True)
(H/'precise-spectral-audit.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
