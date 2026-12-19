"""Directed mixed slopes at selected exact ratios for the two four-support residual seeds."""
from pathlib import Path
from fractions import Fraction
import argparse,glob,json
import numpy as np
from fmm_involution_hk_support import test_case
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for d in json.loads(Path(f).read_text()):segre[d['id']]=d
    data=json.loads(Path('C-FMM-80-HK-coalesced-all-contraction-dimensions.json').read_text())
    o=[]
    for d in data:
        if not d['remaining']:continue
        i,j=d['id'],d['rect'];g=segre[i]['rectangles'][j]
        A,C=(np.array(base[i][c],dtype=int) for c in ('A','C'))
        X=[np.array([Fraction(x) for x in g['A'][k]],dtype=object) for k in d['Aindices']]
        Y=[np.array([Fraction(x) for x in g['C'][k]],dtype=object) for k in d['Cindices']]
        for t in (1,2,-1):
            if 11 in d['fix'] and t!=1:continue
            u=X[0]+(t*X[1] if len(X)>1 else 0);v=Y[0]+(t*Y[1] if len(Y)>1 else 0)
            n=np.lcm.reduce([x.denominator for x in u]);m=np.lcm.reduce([x.denominator for x in v])
            U=np.vstack((A,np.array(u*n,dtype=int)));V=np.vstack((C,np.array(v*m,dtype=int)))
            r=test_case(U,V,d['fix'],d['basis'],slopes=True)
            out=dict(id=i,fix=d['fix'],ratio=t,status=r['status'])
            o.append(out);print(out,flush=True)
            Path(a.out).write_text(json.dumps(o,indent=2))
