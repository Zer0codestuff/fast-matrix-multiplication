"""Reallocate the entire opposite factor of archived paired dyads (exact F2)."""
import argparse,collections,functools,itertools,json,time
from pathlib import Path
import z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--seconds-cell',type=float,default=4.0)
p.add_argument('--axis',type=int,default=1);p.add_argument('--packet',type=int,default=-1);a=p.parse_args()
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
def read(n):return [tuple(next(B)for _ in range(3))for _ in range(n)]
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
    f=Path(f'FMM-A921-exact-F2-tied-packet-rank{len(Q)}-axis{a.axis}.json')
    with f.open('x')as file:
        json.dump(dict(n=F['n'],m=len(Q),**{s:[[v>>j&1 for j in range((49,63,63)[k])]for v in A]for k,(s,A)in enumerate(zip('uvw',zip(*Q)))}),file,separators=(',',':'));file.write('\n')
    return str(f)
for k,(row,raw) in enumerate(zip(T,D)):
    if a.packet>=0 and a.packet!=k:continue
    if time.monotonic()-t0>=a.seconds:break
    base=frozenset(map(tuple,row['atoms']));ax=a.axis;i,j=[t for t in range(3)if t!=ax]
    def pair(t):return t[i],t[j]
    E=sorted({pair(t)for t in base.union(*map(set,raw))});I={t:k for k,t in enumerate(E)}
    P0={};relations=[];N=len(E)
    P=[0]*N
    for t in base:P[I[pair(t)]]^=t[ax]
    @functools.lru_cache(maxsize=6000)
    def vec(t):
        u,v=t;return sum(v<<(j*row['dims'][j0])for j in support(u))
    j0=j
    for z,t in enumerate(E):
        x=vec(t);q=1<<z
        while x:
            m=x.bit_length()-1
            if m not in P0:P0[m]=(x,q);break
            y,b=P0[m];x^=y;q^=b
        if not x:
            assert XOR(vec(E[b])for b in support(q))==0
            relations.append(q)
    parent=list(range(N))
    def root(k):
        while parent[k]!=k:parent[k]=parent[parent[k]];k=parent[k]
        return k
    for x in relations:
        I=list(support(x));h=root(I[0])
        for z in I[1:]:parent[root(z)]=h
    groups=collections.defaultdict(list);K=collections.defaultdict(list)
    for z in range(N):groups[root(z)].append(z)
    for x in relations:K[root((x&-x).bit_length()-1)].append(x)
    out=[]
    for p0,J in sorted(groups.items(),key=lambda z:len(K[z[0]])):
        L=K[p0]
        if not L:continue
        n=sum(bool(P[j])for j in J);r='unknown'
        if not n:continue
        if time.monotonic()-t0<a.seconds:
            d=z3.Solver();d.set(timeout=max(10,int(1000*min(a.seconds_cell,t0+a.seconds-time.monotonic()))))
            Q=[z3.BitVec('q'+str(j),row['dims'][ax])for j in range(len(L))]
            R=[]
            for j in J:
                x=z3.BitVecVal(P[j],row['dims'][ax])
                for b,l in zip(Q,L):
                    if l>>j&1:x=x^b
                R.append(x)
            d.add(z3.PbLe([(x!=0,1)for x in R],n-1));y=d.check();r=str(y)
            if y==z3.sat:
                z=d.model();Y=P[:]
                for j,q in zip(J,R):Y[j]=z.eval(q,model_completion=True).as_long()
                W=[]
                for A,b in zip(E,Y):
                    if not b:continue
                    Z=list(A);Z.insert(ax,b);W.append(tuple(Z))
                assert len(W)<len(base)
                win=witness(k,W);print('VERIFIED',win,flush=True)
        out.append(dict(atoms=len(J),nullity=len(L),baseline=n,result=r))
        if win:break
    reports.append(dict(packet=k,slots=row['slots'],pair_atoms=len(E),kernel_dim=len(relations),components=out))
    print(k,'pair atoms',len(E),'nullity',len(relations),'components',[(x['atoms'],x['nullity'],x['baseline'],x['result'])for x in out],flush=True)
    if win:break
with Path(f'FMM-A921-free-factor-bridge-support-axis{a.axis}-packet{a.packet}.json').open('x')as f:
    json.dump(dict(axis=a.axis,results=reports,witness=win),f,indent=2);f.write('\n')
