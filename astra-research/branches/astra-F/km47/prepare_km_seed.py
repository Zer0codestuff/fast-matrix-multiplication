#!/usr/bin/env python3
"""Read the published KM expression, choose C orientation solely by exact mod-2 verification."""
from pathlib import Path
import numpy as np
import re, json, hashlib, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from lift_core import matmul_target,rank1,bits,residual,xor_words
from prepare_slice_pairs import build
home=Path(__file__).resolve().parent
src=home/'444-47-mod2.exp'
raw=[x for x in src.read_text().splitlines() if x.strip()]
assert len(raw)==47
source=[]
for row in raw:
    terms=row.split('*');assert len(terms)==3
    vectors=[]
    for symbol,term in zip('abc',terms):
        assert term[0]=='(' and term[-1]==')'
        vect=0
        for atom in term[1:-1].split('+'):
            assert re.fullmatch(symbol+'[1-4][1-4]',atom)
            vect ^= 1<<(4*(int(atom[1])-1)+int(atom[2])-1)
        assert vect
        vectors.append(vect)
    source.append(tuple(vectors))
def transpose(x):
    return sum(1<<(4*(i%4)+i//4) for i in bits(x))
target=matmul_target((4,4,4));shape=(16,16,16)
orientations=[source, [(a,b,transpose(c)) for a,b,c in source]]
valid=[i for i,t in enumerate(orientations) if xor_words(rank1(*u,shape) for u in t)==target]
assert len(valid)==1,valid
t=orientations[valid[0]]
seed=home/'km47_seed.npz'
np.savez(seed,**{'4,4,4':np.array([[[r[a]>>j&1 for r in t] for j in range(16)] for a in range(3)],dtype=np.uint8)})
print(json.dumps({'rank':len(t),'transposed_C':bool(valid[0]),'exp_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'npz_sha256':hashlib.sha256(seed.read_bytes()).hexdigest(),'carry_weight':residual(t,shape,target).bit_count()},indent=2))
if '--wide' in sys.argv:
    build(str(seed),str(home/'km47_two_slice_wide'),weight2=True)
