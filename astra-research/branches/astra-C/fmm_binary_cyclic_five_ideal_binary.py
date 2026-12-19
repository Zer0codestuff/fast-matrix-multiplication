"""Orthogonal five-dimensional polar ideal: necessary four Boolean direct summands."""
import argparse,json
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path
from collections import Counter
from fmm_binary_cyclic_diagonal_template import rankrows
from fmm_binary_cyclic_five_regular_models import signature,basis,tr,BIL,linear
from fmm_binary_cyclic_six_simple_poles import ctor,oriented
from fmm_binary_cyclic_five_mixed_transverse import contr
from fmm_binary_cyclic_residual_cubes import transpose

P=argparse.ArgumentParser()
P.add_argument('--out',required=True)
P.add_argument('--general',action='store_true',help='All diagonal maps with support<=5, not only Gorenstein signatures')
a=P.parse_args()
B,F0,T0=ctor();C=Counter();out=[]
sigs=set()
if not a.general:
    J=json.loads(Path('C-FMM-127-F2-six-gorenstein-models.json').read_text())
    sigs.update(tuple(x['signature']) for x in J['models'])
N=511
E=[(e,transpose(e),sum(e<<(9*i) for i in range(9) if e>>i&1)) for e in range(1,512) if linear(e)]
for Z in product(*B):
    S=F0^reduce(xor,Z)
    F=[(S>>(9*i))&N for i in range(9)]
    sig=signature(F,9)
    if a.general:
        if sig[2]>5:continue
    elif sig not in sigs:continue
    C['diagonal_pass']+=1
    H=[B[i][z] for i,z in enumerate(Z)]
    W=basis(F+tr(F,9))
    Filt=[t for t in E if not any(BIL(t[0],w) for w in W)]
    if len(Filt)<4:continue
    C['annihilator_pass']+=1
    for o,V in oriented(T0,H):
        C['oriented']+=1
        D=[e for e,f,L in Filt if contr(V,f)==L]
        C['Boolean_atoms_hist_'+str(len(D))]+=1
        if len(D)<4:continue
        assert all(not BIL(f,g) for i,f in enumerate(D) for g in D[i+1:])
        out.append(dict(bases=H,orientation=o,atoms=D,F=hex(S),signature=sig))
data=dict(counts=dict(C),survivors=out)
Path(a.out).write_text(json.dumps(data,separators=(',',':')))
print(json.dumps(dict(C),indent=2));print('survivors',len(out))
