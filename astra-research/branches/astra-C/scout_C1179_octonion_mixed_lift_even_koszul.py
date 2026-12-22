#!/usr/bin/env python3
import json,math
from pathlib import Path
import numpy as np
from scout_C1175_octonion_mixed_packet_atlas import atoms,rank,mrec

if __name__=='__main__':
 at=atoms();rg=np.random.default_rng(1179);records=[]
 p=Path('C-FMM-1176-MIXED-PACKET-COMMON-IMAGES-12.json');cases=[z['case'] for z in json.loads(p.read_text()) if z['certificate'] is None]
 for c in cases:
    T=at[c['atoms']].sum(axis=0);best=None;joined=[]
    for i in range(3):
        for d,e,reps in ((5,2,20),(6,2,12),(6,3,12),(7,3,20),(8,3,1),(8,4,1)):
            divisor=math.comb(d-1,e);Zmax=None
            for _ in range(reps):
                Z=np.eye(8,dtype=np.int64) if d==8 else rg.integers(-2,3,(d,8));rr=rank(mrec(T,(i,(i+1)%3,(i+2)%3),e,d,Z));
                if Zmax is None or rr>Zmax:Zmax=rr
                if rr>11*divisor:best=dict(axis=i,wedge_dim=d,degree=e,projection=Z.tolist(),rank=rr,cap=11*divisor);break
            joined.append([i,d,e,Zmax,divisor]);
            if best:break
        if best:break
    records.append(dict(case=c,certificate=best,checked=joined));print(c['mask'],best and best['rank'],max(rr/b for i,d,e,rr,b in joined),flush=True)
 Path('C-FMM-1179-MIXED-PACKET-EVEN-KOSZUL.json').write_text(json.dumps(records,indent=2)+'\n')
