#!/usr/bin/env python3
"""Independent standard-library replay of AlphaTensor factors and an explicit mod-4 completion."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json,struct


def native(archive):
    p=Path(archive)
    with ZipFile(p) as z: f=z.read('4,4,4.npy')
    assert f[:8]==b'\x93NUMPY\x01\x00'
    n=struct.unpack_from('<H',f,8)[0];meta=literal_eval(f[10:10+n].decode('ascii').strip())
    assert meta=={'descr':'<i8','fortran_order':False,'shape':(3,16,47)}
    nums=struct.unpack('<'+str(3*16*47)+'q',f[10+n:]);assert set(nums)<={0,1}
    terms=[[[nums[(16*a+i)*47+t] for i in range(16)] for a in range(3)] for t in range(47)]
    return terms,sha256(p.read_bytes()).hexdigest()


def unpack(m):return [m>>i&1 for i in range(16)]


def full_tensors(terms):
    counts=[];ts=[]
    for i in range(16):
        for j in range(16):
            for k in range(16):
                counts.append(sum(a[i]*b[j]*c[k] for a,b,c in terms))
                ts.append(int(i%4==j//4 and j%4==k//4 and k%4==i//4))
    return counts,ts


def check_simple(terms,counts,T):
    s=json.loads(Path('at47_simple_dual.json').read_text());rr=s['rows'];assert len(rr)==s['weight']==len(set(rr))
    assert sum((counts[i]-T[i])//2 for i in rr)%2==1
    pts=[(x//256,x//16%16,x%16) for x in rr]
    for f in terms:
        for mode in range(3):
            n1,n2=[m for m in range(3) if m!=mode]
            for v in range(16):
                assert not sum(f[n1][t[n1]]*f[n2][t[n2]] for t in pts if t[mode]==v)%2
    return len(rr)


def completed():
    s=json.loads(Path('at47_rank3_completion_candidate.json').read_text())
    ts,h=native('alphatensor_factorizations_f2.npz');assert h==s['sha256_npz']
    assert len(ts)==47 and len(s['extra'])==3
    counts,T=full_tensors(ts)
    assert not any((c-r)%2 for c,r in zip(counts,T))
    weight=check_simple(ts,counts,T)
    for i in s['binary_factor_corrections']:
        assert 0<=i<47*48
        ts[i//48][i//16%3][i%16]+=2
    for a,b,c in s['extra']:ts.append([[2*v for v in unpack(a)],unpack(b),unpack(c)])
    counts,T=full_tensors(ts)
    assert not any((c-r)%4 for c,r in zip(counts,T))
    return ts,counts,T,weight


def report():
    ts,c,T,weight=completed()
    return {'axes':['A(i,j)','B(j,k)','C(k,i)'], 'modulus':4,'dimensions':[4,4,4],
            'products':len(ts),'brent_equations_checked':len(c),'exact_eq_mod4':len(c),
            'simple_dual_weight':weight,'terms':ts}

if __name__=='__main__':print(json.dumps(report(),indent=2))
