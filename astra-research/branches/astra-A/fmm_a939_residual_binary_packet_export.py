"""Injectively compact the native five-helper packets open over Q and F2."""
import collections,glob,itertools,json,math
from pathlib import Path
C=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
G=json.load(open('FMM-A834-one-slack-collective-kernel.json'))['result']['open']
def bits(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
def basis(v):
    B={}
    for x in v:
        while x:
            m=x.bit_length()-1
            if m not in B:B[m]=x;break
            x^=B[m]
    return B
def compact(t,p):return sum((t>>j&1)<<i for i,j in enumerate(p))
out=[]
for d in G:
    H=d['helpers'];S=C+H
    R=[tuple(bits(F[s][r])for s in 'uvw')for r in S]
    if any(not all(x)for x in R):continue
    V=list(zip(*R));P=[sorted(basis(v))for v in V]
    R0=[tuple(compact(x,p)for x,p in zip(z,P))for z in R]
    Vs={z[1]for z in R0}
    maps=[]
    for k0,p in enumerate(P):
        D={}
        for z,r in zip(R0,R):
            x=z[k0];v=r[k0]
            while x:
                i=x.bit_length()-1
                if i not in D:D[i]=(x,v);break
                y,w=D[i];x^=y;v^=w
            if not x:assert not v
        def inv(x):
            v=0
            while x:
                i=x.bit_length()-1;y,w=D[i];x^=y;v^=w
            return v
        assert all(inv(z[k0])==r[k0]for z,r in zip(R0,R))
        maps.append([inv(1<<i)for i in range(len(p))])
    out.append(dict(slots=H,physical_slots=S,atoms=R0,projection=P,inverse=maps,colors=sorted(Vs),dims=list(map(len,P))))
with Path('FMM-A939-residual-binary-packet-export.json').open('x')as f:
    json.dump(out,f,separators=(',',':'));f.write('\n')
with Path('tmp/FMM-A939-residual-binary-packet-export.txt').open('x')as f:
    print(len(out),file=f)
    for r in out:
        print(len(r['atoms']),len(r['colors']),file=f)
        for t in r['atoms']:print(*t,file=f)
        print(*r['colors'],file=f)
print('binary residual packets',len(out),collections.Counter(tuple(x['dims'])for x in out),flush=True)
