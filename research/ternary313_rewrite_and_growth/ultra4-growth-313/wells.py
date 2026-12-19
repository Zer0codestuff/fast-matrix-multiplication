"""Exact frozen-source comparator for the original public Wells 313 decomposition.
The evidence replays from the local FMMQ1 copy, with no network. The optional
--provenance raw.json check establishes equality of every rank-one summand
against the pinned public GitHub artifact, up to rational term rescaling/order.
"""
from gauge import *
from replay import brent
from hashlib import sha256
import gzip
ROOT=P.parent/'astra-C'/'7x7x9_m313_public_input_Q.txt.gz'
def local():
    raw=gzip.decompress(ROOT.read_bytes());assert sha256(raw).hexdigest()=='606ea0f00bdaec7a7bf354400c0620f97fc38c4595143d8625382ab61cc14491'
    lines=raw.decode().splitlines();assert lines[0]=='FMMQ1 7 7 9 313'
    T=[[],[],[]]
    for line in lines[1:]:
        it=iter(map(int,line.split()));n=next(it);d=next(it);assert d in (1,3,9)
        for k,N in enumerate([49,63,63]):
            v=[0]*N
            for _ in range(next(it)):
                j=next(it);a=next(it);assert not v[j] and a;v[j]=a
            if k==2:v=[a*(9*n//d) for a in v]
            T[k].append(v)
        assert next(it,None) is None
    assert len(T[0])==313
    return T
def canon(T):
    def one(a,b,c):
        x=next(z for z in a if z);y=next(z for z in b if z);return tuple(tuple(row) for row in ([Q(t,x) for t in a],[Q(t,y) for t in b],[t*x*y for t in c]))
    return Counter(one(*t) for t in zip(*T))
def convertT(T):
    return [T[0],T[1],[[Q(q,9) for q in r] for r in T[2]]]
def check(file):
    raw=file.read_bytes();s=json.loads(raw);assert s['m']==313 and s['n']==[7,7,9]
    T=[[list(map(Q,v)) for v in s[k]] for k in ('u','v','w')]
    c=canon(T);l=canon(convertT(local()));assert c==l
    return {'upstream_sha256':sha256(raw).hexdigest(),'local_uncompressed_sha256':'606ea0f00bdaec7a7bf354400c0620f97fc38c4595143d8625382ab61cc14491','termwise_projective_multiset_equal':sum(c.values()),'unique_terms':len(c)}
def solve(x=None):
    T=local();C=forms(T)
    if x is None:x=real_run(C)
    v=verify(T,C,x);orig=convertT(T)
    assert brent(orig)==194481
    lo=Q(*v['certified_mass_lower'])/(9*63);hi=Q(*v['witness_mass_upper'])/(9*63)
    return {'provenance':'Local factors scaled by 9 for the integer convex-orbit certificate. Divide coefficient masses and peaks by 9 to recover the actual rule.',
            'equations':194481,'gauges':[qr(z) for z in x],'integer_scaled_certificate':v,
            'mean_interval_outward_1e-5':[int(lo*100000//1),-int((-hi)*100000//1)]}
if __name__=='__main__':
    if sys.argv[1]=='--provenance':
        d=check(Path(sys.argv[2]));print(d)
        if len(sys.argv)>3:Path(sys.argv[3]).write_text(json.dumps(d,indent=2)+'\n')
    elif sys.argv[1]=='--verify':
        f=Path(sys.argv[2]);d=json.loads(f.read_text());assert solve([Q(*x) for x in d['gauges']])==d;print('verified original Wells global continuous diagonal-orbit interval',d['mean_interval_outward_1e-5'])
    else:
        d=solve();Path(sys.argv[1]).write_text(json.dumps(d,indent=2)+'\n');print(d['mean_interval_outward_1e-5'])
