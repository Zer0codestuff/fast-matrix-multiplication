#!/usr/bin/env python3
'''Recover the two true local residue product indices in the 153 seed.'''
from pathlib import Path
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2143_open_subtotal_compact_witnesses import coord
from fmm_a2018_KW25_binary_full_shell import tensor
source,F=next(load());F=list(map(enc,F));P=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert source==P['source'];J=json.load(open('FMM-A2143-open-subtotal-compact-jobs.json'))['jobs'];K=json.load(open('FMM-A2146-open-direct-components-jobs.json'));R=[]
for z in K:
    x=J[z['source_job']];S=[i for p in x['active']for i in P['packets'][p]];excl={i for i,h in x['pins']};Y=[v for i,v in enumerate(S)if i not in excl];I=[Y[i]for i in z['old_idx']];T=[F[i]for i in I];W=[coord([t[h]for t in T])for h in range(3)];A=[[W[h][0](v[h])for h in range(3)]for v in T];
    assert tuple(d for q,d in W)==tuple(z['d']) and tensor(A)==tensor(z['terms']);R.append(dict(active=I,target=len(I)-1,shapes=z['d'],F=F,compact=A));
Path('FMM-A2148-global-projection-kernels-jobs.json').write_text(json.dumps(dict(source=source,jobs=R),separators=(',',':'))+'\n')
with Path('FMM-A2148-global-projection-kernels-jobs.txt').open('x')as file:
    file.write(str(len(R))+'\n')
    for X in R:
        I=X['active'];file.write(' '.join(map(str,(len(I),len(F)-len(I),*X['shapes'])))+'\n')
        for i in I:file.write(' '.join(map(str,F[i]))+'\n')
        for i,t in enumerate(F):
            if i not in I:file.write(' '.join(map(str,t))+'\n')
