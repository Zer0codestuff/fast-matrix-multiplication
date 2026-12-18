#!/usr/bin/env python3
"""Order the sparsified anchored variant as the official binary seed; transport its verified circuit."""
from collections import defaultdict,Counter
from copy import deepcopy
from pathlib import Path
import gzip,hashlib,json
from verify_fmm_f01_completion import native,full_tensors
from integer_addition_circuit import basis_maps,check


def keys(t):return tuple(sum((x&1)<<i for i,x in enumerate(v)) for v in t)

def main():
    F=json.loads(Path('at50_flip_retained_result.json').read_text())['output']
    U,h=native('alphatensor_factorizations_f2.npz')
    d=defaultdict(list);extra=[]
    for i,t in enumerate(F):
        x=keys(t)
        if all(x):d[x].append(i)
        else:extra.append(i)
    perm=[d[keys(t)].pop() for t in U]+extra
    assert len(perm)==50 and len(extra)==3 and sorted(perm)==list(range(50))
    S=[F[i] for i in perm];C,T=full_tensors(S);assert C==T
    assert [keys(t) for t in S[:47]]==[keys(t) for t in U] and all(not all(keys(t)) for t in S[47:])
    c0=json.loads(Path('at50_flip_retained_result_addition_circuit.json').read_text())
    c=deepcopy(c0)
    for a in range(2):c['maps'][a]['outputs']=[c0['maps'][a]['outputs'][i] for i in perm]
    inv={old:new for new,old in enumerate(perm)}
    def move(i):return inv[i] if i<50 else i
    H=c['maps'][2];H['gates']=[(move(i),a,move(j),b) for i,a,j,b in H['gates']]
    H['outputs']=[None if p is None else (move(p[0]),p[1]) for p in H['outputs']]
    for r,g in zip(basis_maps(S),c['maps']):check(r,g)
    c['old_indices_in_official_order']=perm
    Path('at50_integer_retained_sparse_circuit.json').write_text(json.dumps(c,separators=(',',':'))+'\n')
    ss=[]
    for t in S:
        x=[1,1]
        for v in t:
            pairs=[(i,x) for i,x in enumerate(v) if x];x.append(len(pairs));x.extend(y for p in pairs for y in p)
        ss.append(' '.join(map(str,x)))
    raw=('FMMQ1 4 4 4 50\n'+'\n'.join(ss)+'\n').encode()
    with open('at50_integer_retained_sparse_FMMQ1.txt.gz','wb') as f:
        with gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0) as g:g.write(raw)
    tt={'terms':S,'format':[4,4,4],'count':50,'modulus':None,'verified_brent':4096,
        'coefficient_histogram':dict(sorted(Counter(v for t in S for u in t for v in u).items())),
        'source_npz_sha256':h,'fmmq_plain_sha256':hashlib.sha256(raw).hexdigest()}
    Path('at50_integer_retained_sparse_factors.json').write_text(json.dumps(tt,separators=(',',':'))+'\n')
    print({k:v for k,v in tt.items() if k!='terms'},c['additions_by_map'],c['addin_total'])
if __name__=='__main__':main()
