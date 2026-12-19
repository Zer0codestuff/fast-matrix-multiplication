"""Audit the pinned direct F2 collection independently, without executing its code."""
import argparse,tarfile,hashlib,json,re
from itertools import product
from pathlib import Path
from fmm_dyadic_tangent_triples import tangent
from fmm_dyadic_catalog_tangent import verify

def parse(s):
    R=[]
    for line in s.strip().splitlines():
        p=re.findall(r'\(([^()]*)\)',line)
        assert len(p)==3
        r=[]
        for f,q in zip('abc',p):
            z=0
            for v in q.split('+'):
                v=v.strip();m=re.fullmatch(f+r'([123])([123])',v);assert m,(f,v)
                i,j=map(int,m.groups());z^=1<<(3*(i-1)+(j-1))
            assert z
            r.append(z)
        R.append(tuple(r))
    assert len(R)==23
    return R

def tran(x):
    return sum(((x>>(3*i+j))&1)<<(3*j+i) for i in range(3) for j in range(3))

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('archive');P.add_argument('--out',required=True);a=P.parse_args()
    X=Path(a.archive);sha=hashlib.sha256(X.read_bytes()).hexdigest()
    assert sha=='bfe79080120ab9eb55e04126d943df7b2c279544bf13ba623488a1f527ca1923'
    c=0;bad=0;K=[]; orientation=None
    with tarfile.open(X,mode='r|gz') as h:
        for m in h:
            if not (m.isfile() and m.name.endswith('.exp')):continue
            R=parse(h.extractfile(m).read().decode())
            orig=R
            P=list(product((False,True),repeat=3))
            if orientation in P:P.remove(orientation);P.insert(0,orientation)
            for s in P:
                R=[tuple(tran(x) if b else x for x,b in zip(z,s)) for z in orig]
                try:verify(R);orientation=s;break
                except AssertionError:pass
            else:
                bad+=1
                if bad<10:print('unverified',m.name,c,flush=True)
                continue
            c+=1
            L=tangent(R)
            if L:K.append(dict(src=m.name,terms=R,triples=L));print(m.name,L,flush=True)
            if c%10000==0:print(c,len(K),flush=True)
    Path(a.out).write_text(json.dumps(dict(sha256=sha,exact_verified_all729=c,unverified=bad,latest_transpose_orientation=orientation,hits=K),indent=2))
    print(c,len(K))
