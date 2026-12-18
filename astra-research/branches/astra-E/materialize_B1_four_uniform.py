"""Specialize the four E20+B1 relations and only write after exact coefficient witnesses pass."""
from collections import defaultdict
from fractions import Fraction as F
import sys,json
import verify_B1_rational_pair_kernels as V
from certify_B1_postmerge_symbolic import raw_relations,gauge,eval_at
from scout_B1_pair_orbit_kernels import data,HERE

def run(d):
    V.d=d;D=data(d);R=defaultdict(list)
    for j,k,C in raw_relations():
        Q=[]
        for t,s in C.items():
            v=eval_at(s*gauge(t),d-6);Q.append([t,str(F(int(v.numerator),int(v.denominator)))])
        R[j].append(Q)
    rows=[dict(mode=j,marks=0,verified_relations=W) for j,W in R.items()]
    ans=V.check(D,0,rows);assert len(ans)==4,[(x['mode'],x['index']) for x in ans]
    out=dict(d=d,verified=ans);W=V.materialize(D,ans);assert len(W['pivots'])==4,W
    out.update(W);(HERE/f'E20-B1-four-pair-pivots-d{d}-certificate.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
