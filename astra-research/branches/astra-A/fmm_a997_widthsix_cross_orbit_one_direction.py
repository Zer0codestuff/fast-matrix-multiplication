"""One exterior dyad direction, recombined across whole binary orbit samples."""
import argparse,collections,itertools,json,random,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--cosets',type=int,default=30)
p.add_argument('--offset',type=int,default=0);p.add_argument('--charts',type=int,default=20);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(938139)
F=json.load(open('FMM-A995-widthsix-binary-export.json'))
A=list(map(int,Path('FMM-A995-widthsix-binary-nearby.txt').read_text().split()));B=iter(A)
assert next(B)==len(F)
def support(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def XOR(L):
    q=0
    for p in L:q^=p
    return q
class Bag:
    def __init__(self):self.R={}
    def add(self,x,z=0):
        while x:
            k=x.bit_length()-1
            if k not in self.R:self.R[k]=(x,z);return True
            y,t=self.R[k];x^=y;z^=t
        return False
    def coord(self,x):
        z=0
        while x:
            k=x.bit_length()-1
            if k not in self.R:return None
            y,t=self.R[k];x^=y;z^=t
        return z
    def mod(self,x):
        for k in sorted(self.R,reverse=True):
            if x>>k&1:x^=self.R[k][0]
        return x
def null(R,n):
    out=[0]
    for i in range(n):
        if i in R.R:continue
        x=1<<i
        for j,w in sorted(R.R.items()):
            if (w[0]&x).bit_count()%2:x|=1<<j
        out.extend([x^t for t in out])
    return out[1:]
def make(A,U,ax,row,col,dim):
    E=Bag();S=[]
    for t in A:
        k=t[0];j=len(S)
        if E.add(k,1<<j):S.append(t)
    if len(S)>19:return None
    W=[0]*len(S)
    for k,target in enumerate(U):
        r=E.coord(target)
        if r is None:return None
        for j in support(r):W[j]|=1<<k
    out=[]
    for (_,u,v),w in zip(S,W):
        if w:t=[None]*3;t[row]=u;t[col]=v;t[ax]=w;out.append(t)
    return out if len(out)<=19 else None
W=[]
for _ in F:
    Q=[]
    for i in range(next(B)):Q.append([tuple(next(B)for j in range(3))for k in range(next(B))])
    W.append(Q)
def search(j,ax,F0,archive):
    row,col=[q for q in range(3)if q!=ax];b=F0['dims'][col]
    def dyad(u,v):return XOR(v<<(b*t)for t in support(u))
    base=[(dyad(t[row],t[col]),t[row],t[col])for t in F0['atoms']]
    U=[XOR(z[0]for z,t in zip(base,F0['atoms'])if t[ax]>>i&1)for i in range(F0['dims'][ax])]
    E=Bag()
    for x,u,v in base:E.add(x,1<<len(E.R))
    assert len(E.R)==20
    D=collections.defaultdict(dict)
    for T in [F0['atoms'],*archive]:
        for t in T:
            u,v=t[row],t[col]
            if u and v:
                x=dyad(u,v);r=E.mod(x)
                D[r][x]=(x,u,v)
    native=list(D.pop(0).values());Q=sorted(D,key=lambda q:(-len(D[q]),q))
    seen=0;tested=0;T0=None;stats=collections.Counter()
    for q in Q[:a.cosets]:
        if time.monotonic()>deadline:break
        O=list(D[q].values())
        if len(O)<2:continue
        seen+=1
        H=native+O;C=Bag()
        for x,u,v in H:C.add(x,1<<len(C.R))
        H0=[C.coord(x)for x,u,v in H];U0=[C.coord(x)for x in U]
        assert len(C.R)==21 and None not in H0 and None not in U0
        B0=Bag()
        for x in U0:B0.add(x,0)
        K=null(B0,21)
        masks={}
        for h in K:
            m=sum(1<<i for i,x in enumerate(H0)if not ((x&h).bit_count()&1))
            masks[h]=m
        seen_m=set()
        o=((1<<len(O))-1)<<len(native);r=len(B0.R)
        K.sort(key=lambda h:(-masks[h].bit_count(),h))
        for i,k in enumerate(K):
            if time.monotonic()>deadline:break
            if masks[k].bit_count()<r:break
            for l in K[i+1:]:
                # All nonzero directions of each dual plane give the same mask.
                h=k^l
                if h<k or h<l:continue
                V=masks[k]&masks[l]
                if V in seen_m:continue
                seen_m.add(V);tested+=1
                if (V&o).bit_count()<2 or V.bit_count()<r:continue
                T0=make([H[j]for j in support(V)],U,ax,row,col,b)
                if T0 is not None:return T0,dict(cosets=len(Q),tested_cosets=seen,joins=tested,native=len(native),coset_size=len(O))
    return None,dict(cosets=len(Q),tested_cosets=seen,joins=tested,native=len(native))
out=[];J=[(j,k)for j in range(len(F))for k in range(3)]
for j,ax in J[a.offset:a.offset+a.charts]:
    if time.monotonic()>deadline:break
    T0,R=search(j,ax,F[j],W[j]);out.append(dict(packet=j,axis=ax,**R))
    print(j,ax,R,flush=True)
    if T0 is not None:
        with Path('FMM-A997-widthsix-candidate.log').open('x')as file:
            print('CANDIDATE',j,ax,len(T0),file=file)
            for t in T0:print(*t,file=file)
        print('CANDIDATE',j,ax,len(T0),flush=True);break
with Path(f'FMM-A997-widthsix-cross-orbit-one-direction-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['joins']for x in out),flush=True)
