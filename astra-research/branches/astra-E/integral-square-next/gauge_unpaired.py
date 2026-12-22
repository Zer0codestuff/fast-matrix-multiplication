#!/usr/bin/env python3
from gauge_ragged import *
D=load();C,K=prior(36,D,[((8,8,8),336,'D1047'),((8,12,12),720,'D1071'),((8,16,16),1248,'D1069'),((12,16,16),1824,'D1069'),((16,16,20),2928,'D1069')])
J=json.loads((H/'adaptive-odd-matched.json').read_text())
N=[19,21,23,25]
O={n:dict(n=n,min=[J[str(n)]['best'],None],orientations=0)for n in N}
for v in [r for r in D if r['format']==[2]*3 and r['rank']==7]:
 try:Z=parse(v)
 except (ValueError,AssertionError,IndexError):continue
 if Z is None:continue
 for n in N:
    P=[flag_options(Z,a,n)for a in range(3)]
    O[n]['orientations']+=math.prod(map(len,P))
    for A,B,H0 in product(*P):
        w=tuple(zip(A[0],B[0],H0[0]))
        r=sum(C[tuple(sorted(t))]for t in w)
        if r<O[n]['min'][0]:
            O[n]['min']=[r,dict(file=v['file'],widths=[A[1][0],B[1][0],H0[1][0]],gauges=[A[1][1],B[1][1],H0[1][1]],leaves=w)]
            print('stronger prior',O[n],flush=True)
f=H/'gl2-unpaired-odd-controls.json';f.write_text(json.dumps(O,indent=2)+'\n');print(O,sh(f),flush=True)
