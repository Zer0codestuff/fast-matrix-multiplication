#!/usr/bin/env python3
"""The actual opposed trace stabilizer contains all four width parabolic shears."""
from collections import defaultdict
from pathlib import Path
from itertools import product
from fractions import Fraction
import json
from verify_C1200_trace_mask_border9_standalone import Field, PAIRS
from scout_C1208_two_ranktwo_masks_borel_model import ModelTwo

def act(M,h,l,g,i):
    a=defaultdict(int)
    if g==0:return {}
    u,j=(M.B if g==1 else M.C)[i]
    if g==1 and j==l:
        p=(u,h);a[M.B.index((0,0) if p==(1,1) else p)]+=(-1 if p==(1,1) else 1)
    if g==2 and j==h:
        p=(u,l);a[M.C.index((0,2) if p==(1,3) else p)]+= (1 if p==(1,3) else -1)
    return dict(a)

def above(M,h,l,V):
    Z=[0]*len(V); ix={q:i for i,q in enumerate(M.triples)}
    for q,c in zip(M.triples,V):
        if not c:continue
        for g in (1,2):
            for i,v in act(M,h,l,g,q[g]).items():
                a=list(q);a[g]=i;Z[ix[tuple(a)]]+=c*v
    return Z

if __name__=='__main__':
    M=ModelTwo(Field(0),4,10);X=json.loads(Path('C-FMM-1216-WIDTH4-BOTH-R10-FORCED-FOOTPRINTS.json').read_text())
    t=list(M.native[0].reshape(-1));out=[]
    for h,l in product(range(2),range(2,4)): assert not any(above(M,h,l,t))
    for obj in X:
        E=[list(map(Fraction,v)) for v in obj['tape']]
        q=[]
        for h,l in product(range(2),range(2,4)):
            T=[above(M,h,l,v) for v in E]
            aa=len(M.F.red(E+T)[0]);q.append(((h,l),aa))
        out.append(dict(case=obj['case'],key=obj['key'],ranks=q))
        print(obj['case'],obj['key'],[r for _,r in q])
    print("survivors",sum(all(v==10 for _,v in R['ranks']) for R in out))
    Path('C-FMM-1217-WIDTH4-BOTH-R10-HIDDEN-SHEAR-EXACT.json').write_text(json.dumps(out,indent=2)+'\n')
