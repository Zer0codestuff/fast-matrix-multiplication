#!/usr/bin/env python3
"""Stand-alone replay of KM anchor, certificates and Brent identities, no NumPy needed."""
from pathlib import Path
import hashlib,json,re
here=Path(__file__).resolve().parent
def read(n):return json.loads((here/n).read_text())
raw=(here/'444-47-mod2.exp').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='3f7d141d494a93fd4a674bae2a31e96e413a8eaa05a224d986afd98641e8051e'
seed=[]
for line in raw.decode().splitlines():
    fs=[]
    for expected,form in zip('abc', line.split('*'),strict=True):
        assert form[0]=='(' and form[-1]==')'
        f=[0]*16
        for atom in form[1:-1].split('+'):
            assert re.fullmatch(expected+r'[1-4][1-4]',atom)
            f[4*(int(atom[1])-1)+int(atom[2])-1]^=1
        fs.append(f)
    seed.append(fs)
assert len(seed)==47
triples=[(i,j,k) for i in range(16) for j in range(16) for k in range(16)]
T=[int(i%4==j//4 and j%4==k//4 and k%4==i//4) for i,j,k in triples]
def contraction(terms):
    # Term at a time (as opposed to primary verifier's equation-at-a-time).
    v=dict.fromkeys(triples,0)
    for a,b,c in terms:
        for i,ai in enumerate(a):
            if not ai:continue
            for j,bj in enumerate(b):
                if not bj:continue
                for k,ck in enumerate(c):
                    if ck:v[i,j,k]+=ai*bj*ck
    return list(v.values())
cts=contraction(seed)
assert all((x-y)%2==0 for x,y in zip(cts,T,strict=True))
dual=read('km47_simple_dual.json')
pts=[triples[i] for i in dual['rows']]
assert len(pts)==len(set(pts))==dual['weight']==391
assert sum((cts[i]-T[i])//2 for i in dual['rows'])%2==1
for t in seed:
    for m in range(3):
        a,b=[j for j in range(3) if j!=m]
        for x in range(16):
            assert not sum(t[a][p[a]]*t[b][p[b]] for p in pts if p[m]==x)%2
def verify(terms,mod):
    assert [[[x%2 for x in f] for f in t] for t in terms[:47]]==seed
    assert len(terms)==50 and all(any(f) for t in terms for f in t)
    assert all(any(not any(x%2 for x in f) for f in t) for t in terms[47:])
    c=contraction(terms)
    assert all((u-v)%mod==0 if mod else u==v for u,v in zip(c,T,strict=True))
    return len(c)
s=read('km50_candidate001_mod4.json')
print('KM source seed checked mod2, carry',sum((x-y)//2%2 for x,y in zip(cts,T,strict=True)),'base dual weight',len(pts))
print('mod4 anchored',verify(s['terms'],4))
for p in sorted(here.glob('km50_candidate001_point*_mod*_factors.json')):
    d=read(p.name);print(p.name,verify(d['terms'],d['modulus']))
p=here/'km50_integer_factors.json'
if p.exists():print('integer anchored:',verify(read(p.name)['terms'],None))
