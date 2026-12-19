#!/usr/bin/env python3
"""Exact maximum numbers of native labels in small common coefficient spaces."""
from pair49_shrink import *
def gen(C):
    avail=set(C);assert len(avail)==49
    R={}
    for d in (2,3,4):
        seen=set();north=[];best=0
        for L in combinations(C,d):
            U={0}
            for w in L:
                if w in U:break
                U|={v^w for v in U}
            else:
                hit=tuple(sorted(U&avail))
                if len(hit)<best:continue
                if len(hit)>best:best=len(hit);north=[];seen=set()
                q=tuple(sorted(U))
                if q in seen:continue
                seen.add(q);north.append((q,hit))
        R[d]={'max':best,'extremal':north}
    return R
if __name__=='__main__':
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    Y=[]
    for m in range(3):
        X=gen([t[m] for t in S]);Y.append(X)
        print(m,{d:(z['max'],len(z['extremal'])) for d,z in X.items()},flush=True)
    (H/f'pair49_C_subspace_caps_{i}.json').write_text(json.dumps(Y,separators=(',',':'))+chr(10))
