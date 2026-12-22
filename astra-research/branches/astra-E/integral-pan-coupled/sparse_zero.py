#!/usr/bin/env python3
"""S=0 Pan with sparse primal and dual two-label charts."""
from itertools import product,combinations,permutations
from functools import lru_cache
from collections import Counter
import gzip,hashlib,math,json,sys,argparse
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from ternary_pan import lin,split

def bases(h):
    d=2*h+2
    w=(1,)*(h+1)+(-1,)*(h+1)
    E=[{}for _ in range(d)];P=[{}for _ in range(d)]
    for i in range(1,h+1):
        p=i;q=h+1+i;p0=0;q0=h+1
        E[p][i-1]=E[q][i-1]=1
        E[p][h+i-1]=E[q0][h+i-1]=1
        P[q][i-1]=P[p0][i-1]=-1
        P[p][h+i-1]=P[q][h+i-1]=1
    assert sum(w)==0
    assert all(not sum(w[k]*A[k].get(i,0)for k in range(d))for A in (E,P)for i in range(2*h))
    assert all(sum(w[k]*P[k].get(i,0)*E[k].get(j,0)for k in range(d))==(i==j)for i,j in product(range(2*h),repeat=2))
    return w,E,P

class Template:
    def __init__(self,h,tight=False):
        self.h=h;self.m=2*h;self.d=2*h+2;self.n=4*h
        self.w,self.E,self.P=bases(h);self.tight=tight
    @lru_cache(maxsize=None)
    def x(self,a,f,g,i,j):
        return {(f*self.m+u)*self.n+(g*self.m+v):p*q for u,p in self.E[i].items()for v,q in self.P[j].items()}
    def symmetric(self,bit,i,j,k):
        if self.tight and any(a==0 and b==self.h+1 for a,b in ((i,k),(j,i),(k,j))):return []
        F=lin((1,self.x(0,bit,bit,a,b))for a,b in ((i,j),(j,k),(k,i)))
        return [(self.w[i]*self.w[j]*self.w[k],(F,)*3)]
    def repeated(self,bit,i,j):
        W=self.w
        D=lin(((W[j],self.x(0,bit,bit,i,i)),(W[i],self.x(0,bit,bit,j,j))))
        S=lin(((1,self.x(0,bit,bit,i,j)),(1,self.x(0,bit,bit,j,i))))
        assert all(abs(q)==1 for q in D.values())
        ans=[]
        if self.tight and W[i]==W[j]:
            assert not (set(D)&set(S))
            F=lin(((W[i],S),(1,D)))
            assert all(abs(q)==1 for q in F.values())
            return [(1,(F,S,S)),(1,(S,F,S)),(1,(S,S,D))]
        if W[i]==W[j]:
            assert all(abs(q)==1 for q in S.values())
            ans.extend([(W[i],(S,)*3)]*2)
        for a in range(3):ans.append((1,tuple(D if a==b else S for b in range(3))))
        return ans
    def pure(self,bit,i):
        return [(self.w[i],(self.x(0,bit,bit,i,i),)*3)]*2
    def mixed(self,bit,i,j,k):
        if self.tight and any(a==0 and b==self.h+1 for a,b in ((i,k),(j,i),(k,j))):return []
        x=self.x;t=1-bit
        A=lin(((-1,x(0,bit,bit,i,j)),(1,x(0,t,bit,j,k)),(1,x(0,bit,t,k,i))))
        B=lin(((1,x(1,bit,t,j,k)),(1,x(1,bit,bit,k,i)),(1,x(1,t,bit,i,j))))
        C=lin(((-1,x(2,t,bit,k,i)),(1,x(2,bit,t,i,j)),(1,x(2,bit,bit,j,k))))
        assert all(abs(q)==1 for L in (A,B,C)for q in L.values())
        return [(self.w[i]*self.w[j]*self.w[k],(A,B,C))]
    def expand(self,row):
        for s,F in row:
            assert abs(s)==1
            L=list(map(split,F))
            for q in product(*L):
                yield s,q
    def rows(self):
        for bit in range(2):
            for i,j,k in combinations(range(self.d),3):
                yield from self.expand(self.symmetric(bit,i,j,k))
                yield from self.expand(self.symmetric(bit,i,k,j))
            for i,j in combinations(range(self.d),2):yield from self.expand(self.repeated(bit,i,j))
            for i in range(self.d):yield from self.expand(self.pure(bit,i))
        for bit,i,j,k in product(range(2),range(self.d),range(self.d),range(self.d)):
            yield from self.expand(self.mixed(bit,i,j,k))
    def ana(self,h):
        # Canonical orbit of every ordered macro tuple, representative in 4 ordinary pairs.
        # Pair label 0 is an anchor and does not participate in relabelling.
        assert self.h>=4
        K={}
        for name,arity in (('symmetric',3),('repeated',2),('pure',1),('mixed',3)):
            # Use ordinary pair labels 1,2,3 to generate first-occurrence-labelled patterns.
            acc=[0]*4
            H=self.h
            def decode(bit,i):return i+(H+1)*bit
            for tags in product(product(range(2),range(arity+1)),repeat=arity):
                L=[];good=True
                for bit,i in tags:
                    if i and i not in L:
                        if i!=len(L)+1:good=False;break
                        L.append(i)
                if not good:continue
                q=tuple(decode(bit,i)for bit,i in tags)
                if name in ('symmetric','repeated') and len(set(q))!=arity:continue
                x=getattr(self,name)(0,*q)
                cnt=sum(math.prod(max(map(abs,k.values()),default=0)for k in F)for _,F in x)
                acc[len(L)]+=cnt
            K[name]=acc
        # Both fine choices. Symmetric orbit has three ordered copies,
        # repeated pair has two ordered copies.
        M={s:math.prod(range(h-r+1,h+1))if h>=r else 0 for s,r in enumerate(range(4))}
        out={}
        for name,F in K.items():
            n=2*sum(c*M[k]for k,c in enumerate(F))
            s={'symmetric':3,'repeated':2}.get(name,1)
            assert n%s==0
            out[name]=n//s
        return out,K

def count(h,tight=False):
    if h>=4:
        ans,K=Template(4,tight).ana(h)
        return sum(ans.values()),ans,K
    M=Template(h,tight)
    n=sum(1 for _ in M.rows())
    return n,{},{}
def save(h,path,tight=False):
    T=Template(h,tight);n,sub,orbit=count(h,tight)
    if tight and h>=4:assert 3*n==64*h**3+204*h*h+320*h
    S=hashlib.sha256();rows=0
    with open(path,'wb')as g,gzip.GzipFile(fileobj=g,filename='',mode='wb',mtime=0,compresslevel=1)as f:
        f.write(f'FMMQ1 {T.n} {T.n} {T.n} {n}\n'.encode())
        for s,U in T.rows():
            q=[s,1]
            for F in U:
                assert F
                q.append(len(F))
                for i,v in sorted(F.items()):
                    assert abs(v)==1
                    q.extend((i,v))
            q=(' '.join(map(str,q))+'\n').encode()
            S.update(q);f.write(q);rows+=1
    assert rows==n,(rows,n)
    return dict(n=T.n,products=rows,count_by_section=sub,orbit=orbit,body_sha=S.hexdigest(),
      artifact_sha=hashlib.file_digest(open(path,'rb'),'sha256').hexdigest(),
      exp=math.log(n,T.n))
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('h',type=int)
    a.add_argument('--out');a.add_argument('--tight',action='store_true')
    q=a.parse_args()
    if q.out:print(json.dumps(save(q.h,q.out,q.tight)))
    else:
        n,c,o=count(q.h,q.tight)
        print(json.dumps(dict(n=4*q.h,products=n,sections=c,orbit=o,exp=math.log(n,4*q.h))))
