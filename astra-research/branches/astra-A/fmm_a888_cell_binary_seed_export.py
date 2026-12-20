"""Injectively compact the native five cells over F2; no rational mod-2 divisors."""
import json,itertools
from pathlib import Path
C=json.load(open('FMM-A884-verify-five-outer-cell-algebras.json'))['results']
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def bits(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
def basis(v):
    B={}
    for x in v:
        while x:
            m=x.bit_length()-1
            if m not in B:B[m]=x;break
            x^=B[m]
    return B
A=[[[bits(F[k][i])for k in 'uvw']for i in c['slots']]for c in C]
for a,b in itertools.combinations(A,2):
    assert [len(basis([p[k]for p in a+b]))for k in range(3)]==[12,18,12]
shapes=[]
def compact(a):
    I=[sorted(basis([P[k]for P in a]))for k in range(3)]
    assert [len(p)for p in I]==[6,9,6]
    return [[sum((p[k]>>t&1)<<i for i,t in enumerate(I[k])) for k in range(3)]for p in a],I
with Path('tmp/A888-binary-core-seeds.txt').open('x')as f:
    for a in A:
        V,I=compact(a);shapes.append(I)
        for t in V:print(*t,file=f)
with Path('FMM-A888-binary-core-projection.json').open('x')as f:
    json.dump(dict(slots=[c['slots']for c in C],projections=shapes),f,indent=2);f.write('\n')
print('verified all 10 pairs are disjoint over F2, compressed dims 6,9,6 per cell')
