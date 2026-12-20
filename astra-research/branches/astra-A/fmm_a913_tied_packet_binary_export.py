"""Injectively compact selected difficult tied packets from the exact integer scheme."""
import collections,itertools,json,math
from pathlib import Path
C=json.load(open('FMM-A884-verify-five-outer-cell-algebras.json'))['results']
F=json.load(open('FMM-A892-quad-common-seed0-full313.json'));cells=(0,1,2,4)
G=json.load(open('FMM-A895-tied-packet-koszul-source0-h6-d7.json'))
hard=[tuple(x['slots'])for x in G if not x['closed']]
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
def span(v):
    A=[0]
    for x in basis(v).values():A.extend([x^y for y in A])
    return A
out=[]
for k,H in enumerate(hard):
    S=[C[c]['slots'][j]for c in cells for j in H]
    R=[tuple(bits(F[s][r])for s in 'uvw')for r in S]
    if any(not all(x)for x in R):continue
    V=list(zip(*R));P=[sorted(basis(v))for v in V]
    assert all(len(u)<=21 for u in P)
    R0=[tuple(compact(x,p)for x,p in zip(z,P))for z in R]
    Vs=set().union(*(span(z[1]for z in R0[c*len(H):(c+1)*len(H)])for c in range(4)))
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
with Path('FMM-A913-tied-packet-binary-export.json').open('x')as f:
    json.dump(out,f,separators=(',',':'));f.write('\n')
with Path('tmp/FMM-A913-tied-packet-binary-export.txt').open('x')as f:
    print(len(out),file=f)
    for r in out:
        print(len(r['atoms']),len(r['colors']),file=f)
        for t in r['atoms']:print(*t,file=f)
        print(*r['colors'],file=f)
print('difficult binary packets',len(out),collections.Counter(tuple(x['dims'])for x in out),flush=True)
