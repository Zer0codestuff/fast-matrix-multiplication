#!/usr/bin/env python3
from pathlib import Path
import sys,json
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral-rectangular'))
from rational_scope import mats,cert
A=[]
for n in (19,21,23,25):
    p=H/f'lille-{n}-lrp.mpl.bz2'
    z=mats(p);k=cert(z,p)
    k.update(size=n,products=len(z[0]))
    A.append(k);print(k,flush=True)
f=H/'rational-scope-next.json';f.write_text(json.dumps(A,indent=2)+'\n')
