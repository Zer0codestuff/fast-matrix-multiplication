#!/usr/bin/env python3
'''F₂ independent Jacobian rank and relation count for the two local charts.'''
from pathlib import Path
from itertools import product
import json
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank
D=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));A=json.load(open('FMM-A2151-open-rational-core-jacobians-result.json'));R=[]
for J,C in zip(D,A):
    F=[tuple(sum((int(Q[0])&1)<<j for j,z in enumerate(v)if (Q:=z.split('/')))for v in t)for t in J['terms']]
    w=len(C['var']);d=J['dims'];L=[]
    for r,h,k in C['var']:
        a,b=(h+1)%3,(h+2)%3;v=0
        for i,j in product(inds(F[r][a]),inds(F[r][b])):
            X=[0]*3;X[h]=k;X[a]=i;X[b]=j;v|=1<<((X[0]*d[1]+X[1])*d[2]+X[2]);
        L.append(v)
    rc=rank(L);z=dict(old=J['k'],dims=d,var=w,mod2_rank=rc,mod2_tangent=w-rc,Q_tangent=C['nullity']);print(z,flush=True);R.append(z)
Path('FMM-A2153-open-core-mod2-jacobians-result.json').write_text(json.dumps(R)+'\n')
