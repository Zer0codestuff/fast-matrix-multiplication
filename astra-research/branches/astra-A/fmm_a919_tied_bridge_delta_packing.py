"""Exact XOR recombination of different temporary-bridge paths in the same tied packet."""
import argparse,collections,functools,itertools,json,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=50);p.add_argument('--width',type=int,default=3);a=p.parse_args()
T=json.load(open('FMM-A913-tied-packet-binary-export.json'))
A=Path('FMM-A918-tied-bridge-delta-archive.txt')
B=iter(map(int,A.read_text().split()));N=next(B);assert N==len(T)
def support(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def XOR(A):
    a=0
    for b in A:a^=b
    return a
def read(n):
    return [tuple(next(B)for _ in range(3))for _ in range(n)]
D=[[read(next(B))for _ in range(next(B))]for _ in range(N)]
assert next(B,None) is None
t0=time.monotonic();reports=[];win=None
def witness(i,C):
    row=T[i];Inv=row['inverse']
    def inv(t,k):return XOR(Inv[k][j]for j in support(t))
    def lift(t):return tuple(inv(x,q)for q,x in enumerate(t))
    F=json.load(open('FMM-A892-quad-common-seed0-full313.json'));J=set(row['physical_slots'])
    def bits(v):return sum((int(x)&1)<<i for i,x in enumerate(v))
    Q=[tuple(bits(F[s][k])for s in 'uvw')for k in range(313)if k not in J]
    Q.extend(lift(t)for t in C)
    def verifier(Z):
        out=set()
        for u,v,w in Z:
            for a,b,c in itertools.product(support(u),support(v),support(w)):
                R=(a,b,c)
                if R in out:out.remove(R)
                else:out.add(R)
        return out
    truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
    assert verifier(Q)==truth and len(Q)<=312
    f=Path(f'FMM-A919-exact-F2-tied-packet-rank{len(Q)}.json')
    with f.open('x')as file:json.dump(dict(n=F['n'],m=len(Q),**{s:[[v>>j&1 for j in range((49,63,63)[k])]for v in A]for k,(s,A)in enumerate(zip('uvw',zip(*Q)))}),file,separators=(',',':'));file.write('\n')
    return str(f)
for k,(row,raw) in enumerate(zip(T,D)):
    if time.monotonic()-t0>=a.seconds:break
    C0=sorted(map(tuple,row['atoms']));base=frozenset(C0);V=set(row['colors'])
    G={tuple(sorted(s))for s in raw};du,dv,dw=row['dims']
    @functools.lru_cache(maxsize=4000)
    def vec(t):
        u,v,w=t;B=sum(w<<(j*dw)for j in support(v))
        return sum(B<<(i*dv*dw)for i in support(u))
    expected=XOR(vec(t)for t in base)
    for S in G:assert XOR(vec(t)for t in S)==expected
    E=sorted(base.union(*map(set,G)));I={t:i for i,t in enumerate(E)}
    uncolored=sum(1<<i for i,t in enumerate(E)if t[1]not in V)
    M0=sum(1<<I[t]for t in base)
    L=sorted({sum(1<<I[t]for t in s)^M0 for s in G}-{0})
    counts=collections.Counter();best=(len(base),0);beststate=None;done=True
    def check(v):
        global best,beststate
        n=v.bit_count();u=(v&uncolored).bit_count()
        if (n,-u)<(best[0],-best[1]):best=(n,u);beststate=v
    for v in L:check(v^M0)
    for i,x in enumerate(L):
        if time.monotonic()-t0>=a.seconds:done=False;break
        for j in range(i):
            y=L[j];T0=x^y^M0;counts[2]+=1;check(T0)
            if a.width==3:
                for z in range(j):
                    counts[3]+=1;check(T0^L[z])
            if best[0]<len(base):break
        if best[0]<len(base):break
    reports.append(dict(packet=k,slots=row['slots'],verified_states=len(G),union_atoms=len(E),counts=dict(counts),
                        full_enum=done and best[0]>=len(base),best=best))
    print(k,'distinct',len(G),'binary atoms',len(E),'combinations',dict(counts),'best',best,flush=True)
    if best[0]<len(base):
        C=[E[j]for j in support(beststate)]
        assert XOR(vec(t)for t in C)==expected
        win=witness(k,C);print('VERIFIED',win,flush=True);break
with Path(f'FMM-A919-tied-bridge-delta-packing-width{a.width}.json').open('x')as f:
    json.dump(dict(results=reports,witness=win),f,indent=2);f.write('\n')
