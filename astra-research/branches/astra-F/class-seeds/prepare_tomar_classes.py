#!/usr/bin/env python3
"""Read only the explicit hexadecimal decomposition table, no TeX execution."""
from pathlib import Path
import numpy as np
from hashlib import sha256
import re, json,sys
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home.parent))
from lift_core import *
from prepare_slice_pairs import build
p=home/'tomar_main.tex';raw=p.read_text()
X=[]
for line in raw.splitlines():
    v=re.findall(r'\\texttt\{([0-9a-f]{4})\}',line)
    if len(v)!=15:continue
    index=int(line.split('&',1)[0].strip())
    assert index==len(X);X.append(list(map(lambda x:int(x,16),v)))
assert len(X)==47
def r4(w):
    V={}
    for i in range(4):
        r=(w>>(4*i))&15
        while r:
            leading=r.bit_length()
            if leading not in V:V[leading]=r;break
            r^=V[leading]
    return len(V)
for i,n in enumerate(('AT47','KM47','C3','C4','C5')):
    T=[row[3*i:3*i+3] for row in X];shape=(16,16,16);goal=matmul_target((4,4,4));assert xor_words(rank1(*v,shape) for v in T)==goal
    W=sum(r4(f) for r in T for f in r)
    assert W==(278,276,272,282,274)[i]
    if n not in sys.argv[1:]:continue
    out=home/n;out.mkdir(exist_ok=True)
    (out/'native_masks.json').write_text(json.dumps({'scheme':n,'terms':T,'brent_mod2':4096,'rank_sum_signature':W,'source_sha256':sha256(p.read_bytes()).hexdigest()},separators=(',',':'))+'\n')
    seed=out/'km47_seed.npz'
    np.savez(seed,**{'4,4,4':np.array([[[r[a]>>j&1 for r in T] for j in range(16)] for a in range(3)],dtype=np.uint8)})
    print(n,'binary coefficient weight',sum(v.bit_count() for row in T for v in row),'carry weight',residual(T,shape,goal).bit_count(),flush=True)
    build(str(seed),str(out/'km47_two_slice_wide'),weight2=True)
