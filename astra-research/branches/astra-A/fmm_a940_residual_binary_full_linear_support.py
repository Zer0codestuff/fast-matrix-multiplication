"""Solve rank reduction over all binary supports in each tied-packet atom dictionary."""
import argparse,collections,functools,itertools,json,time
from pathlib import Path
import z3
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--seconds-cell',type=float,default=5.0);a=p.parse_args()
T=json.load(open('FMM-A939-residual-binary-packet-export.json'))
A=Path('FMM-A939-residual-binary-packet-archive.txt')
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
    F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));J=set(row['physical_slots'])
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
    f=Path(f'FMM-A940-exact-F2-tied-packet-rank{len(Q)}.json')
    with f.open('x')as file:
        json.dump(dict(n=F['n'],m=len(Q),**{s:[[v>>j&1 for j in range((49,63,63)[k])]for v in A]for k,(s,A)in enumerate(zip('uvw',zip(*Q)))}),file,separators=(',',':'));file.write('\n')
    return str(f)
for k,(row,raw) in enumerate(zip(T,D)):
    if time.monotonic()-t0>=a.seconds:break
    base=frozenset(map(tuple,row['atoms']));uncolored=set(row['colors'])
    G={tuple(sorted(s))for s in raw};du,dv,dw=row['dims']
    @functools.lru_cache(maxsize=4000)
    def vec(t):
        u,v,w=t;B=sum(w<<(j*dw)for j in support(v))
        return sum(B<<(i*dv*dw)for i in support(u))
    expected=XOR(vec(t)for t in base)
    for S in G:assert XOR(vec(t)for t in S)==expected
    E=sorted(base.union(*map(set,G)));I={t:i for i,t in enumerate(E)}
    M0=sum(1<<I[t]for t in base)
    P0={};relations=[]
    for i,t in enumerate(E):
        x=vec(t);q=1<<i
        while x:
            m=x.bit_length()-1
            if m not in P0:P0[m]=(x,q);break
            y,z=P0[m];x^=y;q^=z
        if not x:
            assert XOR(vec(E[j])for j in support(q))==0
            relations.append(q)
    parent=list(range(len(E)))
    def root(k):
        while parent[k]!=k:parent[k]=parent[parent[k]];k=parent[k]
        return k
    for x in relations:
        I=list(support(x));h=root(I[0])
        for i in I[1:]:parent[root(i)]=h
    groups=collections.defaultdict(list);K=collections.defaultdict(list)
    for i in range(len(E)):groups[root(i)].append(i)
    for x in relations:K[root((x&-x).bit_length()-1)].append(x)
    out=[]
    for p0,J in sorted(groups.items(),key=lambda z:len(K[z[0]])):
        L=K[p0]
        if not L:continue
        M=sum(1<<j for j in J);basecount=(M&M0).bit_count();C=None;r='unknown'
        if len(L)<=18 and time.monotonic()-t0<a.seconds:
            x=M0&M
            for i in range(1,1<<len(L)):
                x^=L[(i&-i).bit_length()-1]
                if x.bit_count()<basecount:C=x|(M0&~M);break
            r='sat' if C is not None else 'unsat'
        elif time.monotonic()-t0<a.seconds:
            d=z3.Solver();d.set(timeout=max(10,int(1000*min(a.seconds_cell,t0+a.seconds-time.monotonic()))))
            Q=[z3.Bool('q'+str(j))for j in range(len(L))]
            R=[]
            for j in J:
                x=z3.BoolVal(bool(M0>>j&1))
                for b,l in zip(Q,L):
                    if l>>j&1:x=z3.Xor(x,b)
                R.append(x)
            d.add(z3.PbLe([(x,1)for x in R],basecount-1));y=d.check();r=str(y)
            if y==z3.sat:
                z=d.model();C=XOR(l for b,l in zip(Q,L)if z3.is_true(z.eval(b,model_completion=True)))^M0
        out.append(dict(atoms=len(J),nullity=len(L),baseline=basecount,result=r))
        if C is not None:
            W=[E[i]for i in support(C)]
            assert len(W)<len(base) and XOR(vec(t)for t in W)==expected
            win=witness(k,W);print('VERIFIED',win,flush=True);break
    reports.append(dict(packet=k,slots=row['slots'],verified_states=len(G),union_atoms=len(E),kernel_dim=len(relations),components=out))
    print(k,'atoms',len(E),'nullity',len(relations),'components',[(x['atoms'],x['nullity'],x['baseline'],x['result'])for x in out],flush=True)
    if win:break
with Path('FMM-A940-tied-archive-full-linear-support.json').open('x')as f:
    json.dump(dict(results=reports,witness=win),f,indent=2);f.write('\n')
