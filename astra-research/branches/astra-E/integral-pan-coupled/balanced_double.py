#!/usr/bin/env python3
"""Two physical signed banks of opposite total weight. Exact, strict ternary."""
from itertools import product,combinations,permutations
from functools import lru_cache
from pathlib import Path
import gzip,hashlib,json,math,sys,argparse
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from ternary_pan import bases,default_paths,lin,split,count,materialize

def double_modes(h0,h1):
    h=h0+h1;d0=2*h0+1;d=2*h+2
    W=tuple([1]*(h0+1)+[-1]*h0+[-1]*(h1+1)+[1]*h1)
    assert sum(W)==0
    E=[];P=[]
    for a,(t0,t1) in enumerate(zip(default_paths(h0),default_paths(h1))):
        E0,P0,_=bases(h0,t0);E1,P1,_=bases(h1,t1)
        E.append(E0+[{2*h0+k:v for k,v in x.items()}for x in E1])
        P.append(P0+[{2*h0+k:-v for k,v in x.items()}for x in P1])
        for i,j in product(range(2*h),repeat=2):
            assert sum(W[k]*P[a][k].get(i,0)*E[a][k].get(j,0)for k in range(d))==(i==j)
        for bank in (range(d0),range(d0,d)):
            assert all(not sum(W[k]*F[a][k].get(i,0)for k in bank)for F in (E,P)for i in range(2*h))
    return W,E,P

def double_items(h0,h1):
    h=h0+h1;d=2*h+2;m=d-2;n=2*m
    w,EE,PP=double_modes(h0,h1)
    @lru_cache(maxsize=None)
    def x(a,f,g,i,j):
        return {(f*m+u)*n+(g*m+v):p*q for u,p in EE[a][i].items()for v,q in PP[(a+1)%3][j].items()}
    def expand(s,forms):
        assert s in (-1,1)
        for t in product(*(split(f) for f in forms)):
            yield s,t
    for bit in range(2):
        for i,j,k in combinations(range(d),3):
            for a0,b0,c0 in ((i,j,k),(i,k,j)):
                terms=[lin((1,x(a,bit,bit,u,v))for u,v in ((a0,b0),(b0,c0),(c0,a0))) for a in range(3)]
                yield from expand(w[i]*w[j]*w[k],terms)
        for i,j in combinations(range(d),2):
            D=[lin(((w[j],x(a,bit,bit,i,i)),(w[i],x(a,bit,bit,j,j))))for a in range(3)]
            S=[lin(((1,x(a,bit,bit,i,j)),(1,x(a,bit,bit,j,i))))for a in range(3)]
            assert all(abs(q)==1 for H in D for q in H.values())
            if w[i]==w[j]:
                assert all(abs(q)==1 for H in S for q in H.values())
                yield from expand(w[i],S);yield from expand(w[i],S)
            for a in range(3):
                yield from expand(1,[D[b]if a==b else S[b]for b in range(3)])
        for i in range(d):
            for _ in range(2):
                yield from expand(w[i],[x(a,bit,bit,i,i)for a in range(3)])
    for bit,i,j,k in product(range(2),range(d),range(d),range(d)):
        t=1-bit
        A=lin(((-1,x(0,bit,bit,i,j)),(1,x(0,t,bit,j,k)),(1,x(0,bit,t,k,i))))
        B=lin(((1,x(1,bit,t,j,k)),(1,x(1,bit,bit,k,i)),(1,x(1,t,bit,i,j))))
        C=lin(((-1,x(2,t,bit,k,i)),(1,x(2,bit,t,i,j)),(1,x(2,bit,bit,j,k))))
        assert all(abs(q)==1 for L in (A,B,C)for q in L.values())
        yield from expand(w[i]*w[j]*w[k],[A,B,C])

def ceiling(h0,h1):
    h=h0+h1;d=2*h+2;n=4*h
    spl=sum(count(a,default_paths(a))['distinct_surcharge']for a in (h0,h1))
    w,Es,Ps=double_modes(h0,h1)
    rep=0
    T=[bases(h0,path)[2]|{frozenset(k+2*h0+1 for k in e)for e in bases(h1,q)[2]}for path,q in zip(default_paths(h0),default_paths(h1))]
    for i,j in combinations(range(d),2):
        D=[frozenset((i,j)) in r for r in T]
        if w[i]==w[j]:assert not any(D);rep+=10
        else:rep+=2*sum(2**(sum(D)-x)for x in D)
    z=dict(n=n,banks=[h0,h1],distinct=4*math.comb(d,3)+spl,surcharge=spl,repeated=rep,diag=4*d,mixed=2*d**3)
    z['ceiling']=sum(z[q]for q in ('distinct','repeated','diag','mixed'))
    z['exponent']=math.log(z['ceiling'],n)
    if min(h0,h1)>=3:
        num=64*h**3+216*h*h+72*(h0*h0+h1*h1)+386*h+234
        assert num%3==0 and z['ceiling']==num//3
    return z

def save(h0,h1,out):
    base=ceiling(h0,h1);c=base['ceiling'];n=base['n']
    sha=hashlib.sha256()
    N=0
    with open(out,'wb')as g,gzip.GzipFile(fileobj=g,filename='',mode='wb',mtime=0,compresslevel=1)as f:
        f.write(f'FMMQ1 {n} {n} {n} {c}\n'.encode())
        for s,B in double_items(h0,h1):
            t=[s,1]
            for A in B:
                t.append(len(A))
                for i,v in sorted(A.items()):assert abs(v)==1;t.extend((i,v))
            q=(' '.join(map(str,t))+'\n').encode()
            f.write(q);sha.update(q);N+=1
    assert N==c,(N,c)
    return dict(base,actual=N,body_sha=sha.hexdigest(),artifact_sha=hashlib.file_digest(open(out,'rb'),'sha256').hexdigest())

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('h0',type=int);a.add_argument('h1',type=int)
    a.add_argument('--out')
    q=a.parse_args()
    print(json.dumps(save(q.h0,q.h1,q.out)if q.out else ceiling(q.h0,q.h1)),flush=True)
