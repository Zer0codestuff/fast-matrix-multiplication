import json
from fractions import Fraction
from pathlib import Path
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank']
E=json.load(open('FMM-A1153-fast-three-missing-slices-1.json'));C=E['candidates']
def mod(x):
    y=Fraction(x);return y.numerator*pow(y.denominator%103,-1,103)%103
with Path('FMM-A1158-three-slope-modular-1.in').open('x')as file:
    print(len(B),len(B[0][0]),len(B[0][1]),len(C),file=file)
    for u,v in B:print(*(mod(x)for x in u+v),file=file)
    for i,z in enumerate(C):
        print(i,*z['bank_indices'],file=file)
        for key in ('missing_slice','second_missing_slice','third_missing_slice'):
            print(*(mod(x)for r in z[key]for x in r),file=file)
