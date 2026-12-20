"""Binary compaction and exact inverse for a bounded width-six portfolio."""
import itertools,collections,json
from pathlib import Path
from fractions import Fraction as Q
s=Path('fmm_a939_residual_binary_packet_export.py').read_text();exec(s[s.index('C=json.load'):s.index('out=[]')])
E=json.load(open('FMM-A993-widthsix-affine-deformations-offset0.json'))['results']
def bitsQ(v):
    w=[Q(x)for x in v]
    if any(x.denominator%2==0 for x in w):return None
    return sum((x.numerator&1)<<i for i,x in enumerate(w))
def tr(X):
    C=set()
    for u,v,w in X:
        for i,j,k in itertools.product(*[[k for k in range(t.bit_length()) if t>>k&1]for t in (u,v,w)]):
            p=(i,j,k)
            if p in C:C.remove(p)
            else:C.add(p)
    return C
out=[]
for d in E:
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
    S0=[(R0,None)]
    if d['seed']:
        A=json.load(open(d['seed']));U=[tuple(bitsQ(A[k][j])for k in 'uvw')for j in range(293,313)]
        if all(all(x is not None for x in v)for v in U):
            W=[tuple(compact(x,p)for x,p in zip(v,P))for v in U]
            assert tr(W)==tr(R0);S0.append((W,d['seed']))
    for W,path in S0:
        out.append(dict(slots=H,physical_slots=S,atoms=W,projection=P,inverse=maps,colors=sorted(Vs),dims=list(map(len,P)),seed=path))
with Path('FMM-A995-widthsix-binary-export.json').open('x')as f:
    json.dump(out,f,separators=(',',':'));f.write('\n')
with Path('tmp/FMM-A995-widthsix-binary-export.txt').open('x')as f:
    print(len(out),file=f)
    for r in out:
        print(len(r['atoms']),len(r['colors']),file=f)
        for t in r['atoms']:print(*t,file=f)
        print(*r['colors'],file=f)
print('binary width-six packets',len(out),'seeded',sum(bool(x['seed'])for x in out),collections.Counter(tuple(x['dims'])for x in out),flush=True)
