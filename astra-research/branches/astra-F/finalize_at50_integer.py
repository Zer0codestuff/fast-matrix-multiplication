#!/usr/bin/env python3
"""Recover signed integer coefficients from a verified mod-16 lift and export FMMQ1."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import gzip, json
from verify_fmm_f01_completion import native,full_tensors


def export(src='at50_mod16_factors.json'):
    data=json.loads(Path(src).read_text());q=data['terms'];N=data['modulus']//2
    assert N==8 and len(q)==50
    ts=[[[((v+N//2)%N)-N//2 for v in m] for m in r] for r in q]
    assert all(v in (-2,-1,0,1,2) for r in ts for m in r for v in m)
    u,h=native('alphatensor_factorizations_f2.npz')
    assert [[[x%2 for x in v] for v in t] for t in ts[:47]]==u
    assert all(any(all(x%2==0 for x in v) for v in t) for t in ts[47:])
    assert all(any(v) for t in ts for v in t)
    C,T=full_tensors(ts);assert C==T
    out=[]
    for t in ts:
        row=[1,1]
        for f in t:
            pairs=[(i,x) for i,x in enumerate(f) if x]
            row.append(len(pairs));row.extend(v for p in pairs for v in p)
        out.append(' '.join(map(str,row)))
    raw=('FMMQ1 4 4 4 50\n'+'\n'.join(out)+'\n').encode()
    with open('at50_integer_FMMQ1.txt.gz','wb') as fh:
        with gzip.GzipFile(filename='',fileobj=fh,mode='wb',mtime=0) as f:f.write(raw)
    aa={'terms':ts,'format':[4,4,4],'count':50,'modulus':None,'verified_brent':4096,
        'coefficient_histogram':dict(sorted(Counter(v for t in ts for a in t for v in a).items())),
        'alpha_tensor_npz_sha256':h,'fmmq_plain_sha256':sha256(raw).hexdigest()}
    Path('at50_integer_factors.json').write_text(json.dumps(aa,separators=(',',':'))+'\n')
    print('Exact over Z:',4096,'equations;',aa['coefficient_histogram'],'sha256',aa['fmmq_plain_sha256'])

if __name__=='__main__':export()
