#!/usr/bin/env python3
"""Replay the three strict strongest measured public-leaf placement controls and schedules."""
from replay_archives import HERE, replay
from replay_schedules import stage, sign
import gzip
import json
import hashlib

def sh(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run():
    U=[]
    for max0 in json.loads((HERE/'masked-placement.json').read_text()):
        if 'provenance-control' not in max0:continue
        n=max0['n'];m=max0['whole_after_merge'];r=max0['hybrid_whole']
        S=HERE/'matched-placement-arithmetic'
        J=json.loads((S/f'arithmetic-{m}-{r}.json').read_text())
        for data,b,receipt in zip((max0['provenance-control'],max0['provenance-hybrid']),(m,r),J,strict=True):
            z=replay(n,b,data['file'],data['sha'])
            src=HERE/data['file']
            stages=S/receipt['executable']
            assert sh(stages)==receipt['executable_sha256'] and sh(src)==receipt['source_sha256']
            a=json.loads(gzip.decompress(stages.read_bytes()))['stages']
            X,Y,O=stage(a['A'],n*n,b),stage(a['B'],n*n,b),stage(a['out'],b,n*n)
            C=[{}for _ in range(b)]
            for j,row in enumerate(O):
                for i,x in row.items():C[i][j]=x
            d=json.loads(gzip.decompress(src.read_bytes()))['factors']
            for T,K in zip(zip(X,Y,C,strict=True),d,strict=True):
                x,y,o=map(dict,K)
                assert sign(T[0],x)*sign(T[1],y)*sign(T[2],o)==1
            g=[len(a[k]['gates'])for k in ('A','B','out')]
            assert sum(g)==receipt['add_sub_total'] and g==receipt['add_sub_by_stage']
            U.append(dict(**z,addition_tape=stages.name,addition_sha=sh(stages),
                          add_sub_by_leg=g,add_sub_total=sum(g)))
    return U
if __name__=='__main__':print(json.dumps(run(),indent=2))
