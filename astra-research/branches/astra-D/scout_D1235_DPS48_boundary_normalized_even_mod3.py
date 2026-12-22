#!/usr/bin/env python3
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json,numpy as np
from sympy import Matrix,Rational
D=json.loads(Path('verify-D1232-DPS48-boundary-odd-split-joint.json').read_text())
C=[Matrix([[Rational(t)for t in r]for r in p[0]])for p in D['cross_blocks']]
T=np.array([[[Rational(t)for t in r]for r in p]for p in D['even_target']],object)
for a,X in enumerate(C):T=np.moveaxis((np.array(X.inv().tolist(),object)@np.moveaxis(T,a,0).reshape(4,16)).reshape(4,4,4),0,a)
for x in T.flat:
 q=Fraction(str(x));print(q.numerator*pow(q.denominator,-1,3)%3)
