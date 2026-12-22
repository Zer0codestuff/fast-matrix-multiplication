#!/usr/bin/env python3
"""Signed sparse-zero Pan after independent pair-label selection at each physical vertex."""
from itertools import product,combinations,permutations
from functools import lru_cache
from collections import Counter
import math,sys,gzip,json,hashlib,argparse
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-coupled'))
from sparse_zero import bases,lin,split

class R:
    def __init__(self,masks):
        self.h=len(masks);self.m=2*self.h;self.d=2*self.h+2;self.b=self.h+1
        self.w,self.E,self.P=bases(self.h)
        self.live=[[i for i,c in enumerate(masks)if c>>a&1]for a in range(3)]
        self.n=[4*len(live)for live in self.live]
        self.I=[{}for _ in range(3)]
        for a,L in enumerate(self.live):
            d=len(L)
            for k,t in enumerate(L):
                self.I[a][t]=k;self.I[a][t+self.h]=k+d
    @lru_cache(maxsize=None)
    def x(self,a,f,g,i,j):
        b=(a+1)%3;A=self.I[a];B=self.I[b]
        return {(f*(self.n[a]//2)+A[u])*self.n[b]+g*(self.n[b]//2)+B[v]:p*q
                for u,p in self.E[i].items()if u in A for v,q in self.P[j].items()if v in B}
    def skip(self,i,j,k):
        return (self.b,0) in ((i,j),(j,k),(k,i))
    def symmetric(self,bit,i,j,k):
        if self.skip(i,j,k):return []
        F=[lin((1,self.x(a,bit,bit,u,v))for u,v in ((i,j),(j,k),(k,i)))for a in range(3)]
        return [(self.w[i]*self.w[j]*self.w[k],F)]
    def repeated(self,bit,i,j):
        W=self.w
        D=[lin(((W[j],self.x(a,bit,bit,i,i)),(W[i],self.x(a,bit,bit,j,j))))for a in range(3)]
        S=[lin(((1,self.x(a,bit,bit,i,j)),(1,self.x(a,bit,bit,j,i))))for a in range(3)]
        if W[i]==W[j]:
            A=[lin(((W[i],s),(1,d)))for s,d in zip(S,D)]
            return [(1,(A[0],S[1],S[2])),(1,(S[0],A[1],S[2])),(1,(S[0],S[1],D[2]))]
        return [(1,tuple(D[b]if a==b else S[b]for b in range(3)))for a in range(3)]
    def pure(self,bit,i):
        return [(self.w[i],tuple(self.x(a,bit,bit,i,i)for a in range(3)))]*2
    def mixed(self,bit,i,j,k):
        if self.skip(i,j,k):return []
        x=self.x;t=1-bit
        A=lin(((-1,x(0,bit,bit,i,j)),(1,x(0,t,bit,j,k)),(1,x(0,bit,t,k,i))))
        B=lin(((1,x(1,bit,t,j,k)),(1,x(1,bit,bit,k,i)),(1,x(1,t,bit,i,j))))
        C=lin(((-1,x(2,t,bit,k,i)),(1,x(2,bit,t,i,j)),(1,x(2,bit,bit,j,k))))
        return [(self.w[i]*self.w[j]*self.w[k],(A,B,C))]
    def expand(self,row):
        for s,F in row:
            assert abs(s)==1
            L=list(map(split,F))
            for q in product(*L):yield s,q
    def rows(self):
        for bit in (0,1):
            for i,j,k in combinations(range(self.d),3):
                yield from self.expand(self.symmetric(bit,i,j,k))
                yield from self.expand(self.symmetric(bit,i,k,j))
            for i,j in combinations(range(self.d),2):yield from self.expand(self.repeated(bit,i,j))
            for i in range(self.d):yield from self.expand(self.pure(bit,i))
        for bit,i,j,k in product(range(2),range(self.d),range(self.d),range(self.d)):
            yield from self.expand(self.mixed(bit,i,j,k))

def polynomial():
    Q=Counter()
    for name,arity in (('symmetric',3),('repeated',2),('pure',1),('mixed',3)):
        for tags in product(product(range(2),range(arity+1)),repeat=arity):
            D=[]
            for b,i in tags:
                if i and i not in D:
                    if i!=len(D)+1:break
                    D.append(i)
            else:
                q=tuple(i+5*b for b,i in tags)
                if name in ('symmetric','repeated')and len(set(q))!=arity:continue
                for s in product(range(1,8),repeat=len(D)):
                    U=R((*s,*(7 for i in range(4-len(s)))))
                    H=getattr(U,name)(0,*q)
                    cost=sum(math.prod(max(map(abs,c.values()),default=0)for c in t)for _,t in H)
                    if cost:Q[tuple(Counter(s).get(i,0)for i in range(1,8))]+=12//{'symmetric':3,'repeated':2}.get(name,1)*cost
                    U.x.cache_clear()
    return sorted(Q.items())

def evalq(P,v):
    # Falling-factorial combinations by membership type.
    U=[(1,h,h*(h-1),h*(h-1)*(h-2))for h in v]
    t=sum(z*math.prod(u[k]for u,k in zip(U,w))for w,z in P)
    assert t%6==0
    return t//6

def materialize(P,v,out):
    R0=R([i for i,c in enumerate(v,1)for _ in range(c)])
    n=evalq(P,v);shape=R0.n;assert min(shape)>=16
    with open(out,'wb')as g,gzip.GzipFile(fileobj=g,filename='',mode='wb',mtime=0,compresslevel=1)as f:
        f.write((' '.join(map(str,('FMMQ1',*shape,n)))+'\n').encode());r=0
        for s,U in R0.rows():
            H=[s,1]
            for V in U:
                assert V;H.append(len(V))
                for i,w in sorted(V.items()):assert abs(w)==1;H.extend((i,w))
            f.write((' '.join(map(str,H))+'\n').encode());r+=1
    assert r==n
    return dict(shape=shape,products=n,membership=v,sha=hashlib.file_digest(open(out,'rb'),'sha256').hexdigest())

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--poly',default='ragged-zero-polynomial.json')
    a.add_argument('--make',action='store_true')
    a.add_argument('--membership',type=int,nargs=7)
    a.add_argument('--out')
    q=a.parse_args()
    if q.make:
        P=polynomial()
        Path(q.poly).write_text(json.dumps(P,separators=(',',':'))+'\n')
        print('coefficients',len(P))
    else:
        P=json.loads(Path(q.poly).read_text())
        if q.out:print(json.dumps(materialize(P,q.membership,q.out)))
        else:print(evalq(P,q.membership))
