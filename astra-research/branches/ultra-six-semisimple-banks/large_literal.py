#!/usr/bin/env python3
"""Sparse loss masks for general-purpose ordinary square tail deletion."""
from spectral_atlas import *
from itertools import combinations
import hashlib, time
OUT=Path(__file__).resolve().parent


def keys(n,k):return [sum(1<<j for j in X)for X in combinations(range(n),k)]


def which(x):
    while x:
        v=x&-x;yield v.bit_length()-1;x^=v


class Board:
    def __init__(self,n,k,T,h):
        self.n=n;self.k=k;self.keys=keys(n,k);self.N=len(self.keys);self.I={m:i for i,m in enumerate(self.keys)}
        self.global0=0;self.global1=defaultdict(int);self.global2=defaultdict(int)
        self.a0={};self.a1={};self.a2={};W=[tuple(m for m in self.keys if m>>i&1)for i in range(n)]
        self._mask0=(1<<len(T))-1
        for i,(*V,)in enumerate(T):
            X=V[h+1];row_at=defaultdict(int);all_cols=0
            for u in X:
                x,y=divmod(u,n);row_at[y]|=1<<x;all_cols|=1<<y
            b=1<<i
            m=all_cols.bit_count()
            if m<=k:
                if m==0:self.global0|=b
                elif m==1:self.global1[all_cols]|=b
                else:self.global2[all_cols]|=b
            E={};F={}
            for c,R in row_at.items():
                d=R.bit_count()
                if d==1:E[R]=E.get(R,0)|(1<<c)
                elif d==2 and k==2:F[R]=F.get(R,0)|(1<<c)
            if k==1:
                for row,col in E.items():
                    left=all_cols&~col
                    if left.bit_count()>1:continue
                    if left:self.a1[row,left]=self.a1.get((row,left),0)|b
                    else:self.a0[row]=self.a0.get(row,0)|b
            else:
                Rs=set(F)
                for j in E:Rs.update(W[j.bit_length()-1])
                for row in Rs:
                    j=row&-row;col=E.get(j,0)|E.get(row^j,0)|F.get(row,0);left=all_cols&~col;s=left.bit_count()
                    if s>2:continue
                    if s==0:self.a0[row]=self.a0.get(row,0)|b
                    elif s==1:self.a1[row,left]=self.a1.get((row,left),0)|b
                    else:self.a2[row,left]=self.a2.get((row,left),0)|b
        global_or=self.global1;self.g=[];self.pairs=[]
        for col in self.keys:
            j=col&-col;l=col^j;self.pairs.append((j,l))
            self.g.append(self.global0|global_or[j]|global_or[l]|self.global2[col])

    def get(self,i,j):
        a=self.keys[i];b=self.keys[j];c,d=self.pairs[j]
        return self.g[j]|self.a0.get(a,0)|self.a1.get((a,c),0)|self.a1.get((a,d),0)|self.a2.get((a,b),0)

    def audit(self,T,h,i,j):
        a=self.keys[i];b=self.keys[j];real=0
        for k,(*V,)in enumerate(T):
            if all(a>>(q//self.n)&1 or b>>(q%self.n)&1 for q in V[h+1]):real|=1<<k
        assert self.get(i,j)==real


def find(B,v):
    m=B[0].N;rng=random.Random(v.seed);k=B[0].k;keys=B[0].keys;N=len(keys)
    q=[(x,x,x)for x in rng.sample(range(N),min(N,50))];q.extend(tuple(rng.randrange(N)for _ in range(3))for j in range(v.starts))
    q[:0]=[(0,0,0),(N-1,N-1,N-1)]
    entries=[];best=-1;won=None
    def score(a,b,c):return (B[0].get(a,b)|B[1].get(b,c)|B[2].get(c,a)).bit_count()
    for i,P in enumerate(q):
        Z=list(P);s=score(*Z)
        for k0 in range(v.sweeps):
            order=[0,1,2];rng.shuffle(order);change=False
            for h in order:
                j=(h+1)%3;l=(h+2)%3;side=B[j].get(Z[j],Z[l]);g1=B[h].get;g2=B[l].get;L=Z[l];J=Z[j]
                y,z=max(((side|g1(k,J)|g2(L,k)).bit_count(),k)for k in range(N))
                if y>s:Z[h]=z;s=y;change=True
            if not change:break
        if s>best:best=s;won=tuple(Z)
        entries.append(s)
    return won,best,dict(starts=len(q),min_kill=min(entries),max_kill=max(entries),mean_kill=sum(entries)/len(entries))


def crop(T,n,K):
    maps=[];d=len(K[0]);F=[dict((i,j)for j,i in enumerate(a))for a in K];R=[]
    for w,*A in T:
        V=[]
        for h,Z in enumerate(A):
            f,g=F[h],F[(h+1)%3];U={}
            for u,z in Z.items():
                i,j=divmod(u,n)
                if i in f and j in g:U[f[i]*d+g[j]]=z
            if not U:break
            V.append(U)
        if len(V)==3:R.append((w,*V))
    return R


def make(f,k,v):
    d,T=load(f);n=d[0];assert d==(n,)*3
    print(json.dumps(dict(source=f.name,n=n,k=k,r=len(T),sha256=hashlib.sha256(f.read_bytes()).hexdigest())),flush=True)
    B=tuple(Board(n,k,T,h)for h in range(3));P,r,S=find(B,v)
    for h in range(3):B[h].audit(T,h,P[h],P[(h+1)%3])
    K=tuple(tuple(i for i in range(n)if not(B[0].keys[p]>>i&1))for p in P);V=crop(T,n,K);assert len(V)==len(T)-r
    z=n-k;ring='Z'if all(w.denominator==1 and all(v.denominator==1 for A in U for v in A.values())for w,*U in V)else'Q';
    p=OUT/f'{z}x{z}x{z}_r{len(V)}_{ring}_large-literal-{f.name.split(".")[0]}.fmm.gz'
    if v.export:writes(p,(z,z,z),V)
    print(json.dumps(dict(source=f.name,n=z,rank=len(V),ring=ring,dropped=[list(which(B[0].keys[p]))for p in P],literal_certificate=bool(v.export),witness=p.name if v.export else None,notes=S)),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('spec',nargs='+');a.add_argument('--seed',type=int,default=173911);a.add_argument('--starts',type=int,default=120);a.add_argument('--sweeps',type=int,default=14);a.add_argument('--export',action='store_true');o=a.parse_args()
    for s in o.spec:
        k,f=s.split('::');make(Path(f),int(k),o)
