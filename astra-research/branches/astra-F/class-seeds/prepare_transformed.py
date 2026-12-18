#!/usr/bin/env python3
"""Sparsify the exact paper anchor using reversible shared-index basis changes."""
from pathlib import Path
import numpy as np
import sys,json
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'km47'),str(here.parent)]
from sparse_gauge import optimize,share,restore
from prepare_slice_pairs import build
from lift_core import *
from verify_fmm_f01_completion import unpack
name=sys.argv[1]
src=json.loads((here/name/'native_masks.json').read_text())['terms']
F=[[unpack(v) for v in x] for x in src]
m,H,ops=optimize(F,15);H=[[[(x&1) for x in f] for f in t] for t in H]
mask=lambda f:sum((x&1)<<j for j,x in enumerate(f))
assert [[mask(f) for f in t] for t in restore(H,ops)]==src
p=here/(name+'-sparse');p.mkdir(exist_ok=True)
(p/'outer_basis_ops.json').write_text(json.dumps({'scheme':name,'ops':ops,'native_weight':sum(v.bit_count() for x in src for v in x),'sparse_weight':m},separators=(',',':'))+'\n')
B=[tuple(mask(f) for f in t) for t in H]
T=matmul_target((4,4,4));s=(16,16,16)
assert residual(B,s,T)
seed=p/'km47_seed.npz'
np.savez(seed,**{'4,4,4':np.array([[[r[a]>>j&1 for r in B] for j in range(16)] for a in range(3)],dtype=np.uint8)})
print(name,'native',sum(v.bit_count() for row in src for v in row),'sparse',m,'carry',residual(B,s,T).bit_count(),flush=True)
build(str(seed),str(p/'km47_two_slice_wide'),weight2=True)
