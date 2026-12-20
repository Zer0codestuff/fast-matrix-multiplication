#!/usr/bin/env python3
import json
from pathlib import Path
P='strassen_nested_quota4_nine_code17_zero_center_full_gauges_m0'
A={}
for l in open(P+'.in'):
 r=list(map(int,l.split())); k=(r[0],*r[11:14]);assert k not in A and r[14]==len(r[15:]);A[k]=set(r[15:])
B={}
for l in open(P+'.txt'):
 r=list(map(int,l.split()));k=tuple(r[:4]);assert k not in B;B[k]=set(r[4:])
assert A.keys()==B.keys() and len(A)==144 and sum(map(len,A.values()))==23040 and not any(B.values())
assert 'incomplete 0' in Path(P+'.log').read_text()
print('all',len(A),'gauge rows; all 23040 star maps; zero false claims inferred from cutoffs')
