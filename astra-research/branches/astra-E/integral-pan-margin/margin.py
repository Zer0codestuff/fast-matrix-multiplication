#!/usr/bin/env python3
"""S=0 sparse Pan with optional one-sided extra coordinate in each axis/fine phase."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter
from functools import lru_cache
import sys,json,math,gzip
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-coupled'))
from sparse_zero import bases,lin,split

def survivor():
    ans=Counter()
    def f(F):
        E=[x[0]for x in F]
        if len(set(E))!=2:return
        u=next(i for i in set(E)if E.count(i)==1)
        v=next(i for i in set(E)if E.count(i)==2)
        if u!=(v+1)%3:return # unique endpoint at source, E marginal zero
        ans[tuple((int(l==u),f,g)for l,f,g,s in F)]-=math.prod(s for l,f,g,s in F)
    for t in range(2):
        for u,v in product(range(3),repeat=2):
            f([(l,t,t,1)for l in (0,u,v)])
        r=1-t
        L=[[(0,t,t,-1),(1,r,t,1),(2,t,r,1)],
           [(1,t,r,1),(2,t,t,1),(0,r,t,1)],
           [(2,r,t,-1),(0,t,r,1),(1,t,t,1)]]
        for F in product(*L):f(F)
    return {k:v for k,v in ans.items()if v}
L=survivor()

class Tape:
    def __init__(self,h,flags):
        self.h=h;self.m=2*h;self.d=2*h+2;self.flags=flags
        self.axis_act=[a for a in range(3) if any(flags[a])]
        self.tight=len(self.axis_act)<=1
        self.w,e,p=bases(h)
        self.n=[4*h+sum(f) for f in flags]
        self.E=[];self.P=[];self.extra=[];self.ghost=[]
        for a in range(3):
            ea=[];pa=[];xa=[];ga=[];j=0
            for b in range(2):
                k=j+2*h
                use=flags[a][b]
                ea.append([{u+j:v for u,v in g.items()}|({k:1} if use and q in (0,h+1) else {})for q,g in enumerate(e)])
                pa.append([{k:1} if use and q==0 else {u+j:v for u,v in g.items()}for q,g in enumerate(p)])
                xa.append(k if use else None)
                ga.append(set(range(j,j+h))|{k} if use else set())
                j=k+use
            self.E.append(ea);self.P.append(pa);self.extra.append(xa);self.ghost.append(ga)
            for b in range(2):
                assert all(sum(self.w[i]*v.get(k,0)for i,v in enumerate(ea[b]))==0 for k in range(j))
                assert all(sum(self.w[i]*v.get(k,0)for i,v in enumerate(pa[b]))==int(k in ga[b]) for k in range(j))
                assert all(sum(self.w[i]*pa[b][i].get(k,0)*ea[b][i].get(l,0)for i in range(self.d))==int(k==l)
                           for k,l in product(sorted(set().union(*pa[b])),repeat=2))
    @lru_cache(maxsize=None)
    def x(self,a,f,g,i,j):
        b=(a+1)%3
        return {u*self.n[b]+v:p*q for u,p in self.E[a][f][i].items()for v,q in self.P[b][g][j].items()}
    @lru_cache(maxsize=None)
    def y(self,a,f,g,i):
        b=(a+1)%3
        return {u*self.n[b]+v:p for u,p in self.E[a][f][i].items() for v in self.ghost[b][g]}
    def symmetric(self,bit,i,j,k):
        if self.tight and any((a,b)==(self.h+1,0) for a,b in ((i,j),(j,k),(k,i))):return []
        F=[lin((1,self.x(a,bit,bit,u,v))for u,v in ((i,j),(j,k),(k,i))) for a in range(3)]
        return [(self.w[i]*self.w[j]*self.w[k],F)]
    def sym_anchor(self,bit):
        if not (self.tight and self.axis_act):return []
        a=self.axis_act[0]
        if not self.flags[a][bit]:return []
        return [(1,[self.x(b,bit,bit,(0 if a==b else self.h+1),0)for b in range(3)])]
    def repeated(self,bit,i,j):
        W=self.w
        D=[lin(((W[j],self.x(a,bit,bit,i,i)),(W[i],self.x(a,bit,bit,j,j))))for a in range(3)]
        S=[lin(((1,self.x(a,bit,bit,i,j)),(1,self.x(a,bit,bit,j,i))))for a in range(3)]
        F=[lin(((W[i],s),(1,d)))for s,d in zip(S,D)]
        if W[i]==W[j]:
            A=[(W[i],S)]*2+[(1,[D[b]if a==b else S[b]for b in range(3)])for a in range(3)]
            B=[(1,[(F[b]if a<2 else D[b]) if a==b else S[b]for b in range(3)])for a in range(3)]
            # Choose which two of the three additions absorb the S^3 terms.
            for c in range(3):
                Z=[(1,[(D[b]if a==c else F[b]) if a==b else S[b]for b in range(3)])for a in range(3)]
                if self.cost(Z)<self.cost(A):A=Z
            return A
        return [(1,[D[b]if a==b else S[b]for b in range(3)])for a in range(3)]
    def pure(self,bit,i):
        F=[self.x(a,bit,bit,i,i)for a in range(3)]
        return [(self.w[i],F)]*2
    def pure_margin(self,bit,i):
        return [(1,[self.y(a,bit,bit,i)if a==g else self.x(a,bit,bit,i,i)for a in range(3)])for g in range(3)]
    def mixed(self,bit,i,j,k):
        if self.tight and any((a,b)==(self.h+1,0) for a,b in ((i,j),(j,k),(k,i))):return []
        t=1-bit;x=self.x
        A=lin(((-1,x(0,bit,bit,i,j)),(1,x(0,t,bit,j,k)),(1,x(0,bit,t,k,i))))
        B=lin(((1,x(1,bit,t,j,k)),(1,x(1,bit,bit,k,i)),(1,x(1,t,bit,i,j))))
        C=lin(((-1,x(2,t,bit,k,i)),(1,x(2,bit,t,i,j)),(1,x(2,bit,bit,j,k))))
        return [(self.w[i]*self.w[j]*self.w[k],(A,B,C))]
    def margin(self,_,i,j):
        out=[]
        for c,g,f in product(range(3),range(2),range(2)):
            b=(c+2)%3;a=(c+1)%3
            # For each of the actually printed masked fine pairs, one
            # doubled factor is held fixed and the other is a difference.
            R=[(T,v)for T,v in L.items()if T[c]==(1,f,g)]
            if not R:continue
            groups={}
            for T,v in R:
                groups.setdefault(T[a],[]).append((v,self.x(b,T[b][1],T[b][2],i,j)))
            for (p,u,v),terms in groups.items():
                assert not p
                assert len(terms)==2
                F=[{} for _ in range(3)];F[c]=self.y(c,f,g,j);F[a]=self.x(a,u,v,i,j)
                F[b]=lin(terms)
                out.append((self.w[i]*self.w[j],F))
        return out
    @staticmethod
    def cost(F):
        return sum(abs(s)*math.prod(max(map(abs,u.values()),default=0) for u in X)for s,X in F)
    def counts(self):
        ans=Counter()
        for bit in range(2):
            for i,j,k in combinations(range(self.d),3):
                ans['distinct']+=self.cost(self.symmetric(bit,i,j,k))+self.cost(self.symmetric(bit,i,k,j))
            ans['distinct']+=self.cost(self.sym_anchor(bit))
            for i,j in combinations(range(self.d),2):ans['repeat']+=self.cost(self.repeated(bit,i,j))
            for i in range(self.d):
                ans['diagonal']+=self.cost(self.pure(bit,i))+self.cost(self.pure_margin(bit,i))
            for i,j,k in product(range(self.d),repeat=3):
                ans['mixed']+=self.cost(self.mixed(bit,i,j,k))
        for i,j in product(range(self.d),repeat=2):ans['correction']+=self.cost(self.margin(0,i,j))
        return dict(n=self.n,flags=self.flags,counts=ans,total=sum(ans.values()))
    def rows(self):
        def exp(F):
            for s,X in F:
                sig=1 if s>0 else -1
                for _ in range(abs(s)):
                    for t in product(*(split(u)for u in X)):yield(sig,t)
        for bit in range(2):
            for i,j,k in combinations(range(self.d),3):
                yield from exp(self.symmetric(bit,i,j,k))
                yield from exp(self.symmetric(bit,i,k,j))
            yield from exp(self.sym_anchor(bit))
            for i,j in combinations(range(self.d),2):yield from exp(self.repeated(bit,i,j))
            for i in range(self.d):
                yield from exp(self.pure(bit,i));yield from exp(self.pure_margin(bit,i))
            for i,j,k in product(range(self.d),repeat=3):yield from exp(self.mixed(bit,i,j,k))
        for i,j in product(range(self.d),repeat=2):yield from exp(self.margin(0,i,j))

def replay(q):
    M=Counter()
    for s,T in q.rows():
        for (i,u),(j,v),(k,w) in product(*(z.items()for z in T)):
            M[i,j,k]+=s*u*v*w
    M={k:v for k,v in M.items()if v}
    a,b,c=q.n
    N={(i*b+j,j*c+k,k*a+i):1 for i,j,k in product(range(a),range(b),range(c))}
    assert M==N,(len(M),len(N),list((M.keys()-N.keys()))[:10])
    return len(N)

if __name__=='__main__':
    H=int(sys.argv[1])
    print(json.dumps({str(k):v for k,v in L.items()}))
    for f in list(sys.argv[2:]) or ['000000','100000','110000','101010','101001','111111']:
        g=[[int(f[2*i+b])for b in range(2)]for i in range(3)]
        q=Tape(H,g);r=q.counts()
        if H<=4:r['verified_nonzero_ordered']=replay(q)
        print(json.dumps(r),flush=True)
