#!/usr/bin/env python3
"""Signed weighted Pan, ternarized by separate physical alternating path bases."""
from itertools import product, permutations, combinations
from functools import lru_cache
import argparse, gzip, hashlib, json, math, sys

U=[(1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1)]
V=[(1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)]
W=[(1,0,0,1),(0,1,0,-1),(0,0,1,1),(1,1,0,0),(-1,0,1,0),(0,0,0,1),(1,0,0,0)]

def check_strassen():
    for a,b,c in product(range(4),repeat=3):
        q=int(a%2==b//2 and b%2==c//2 and c%2==a//2)
        assert sum(x[a]*y[b]*z[c]for x,y,z in zip(U,V,W))==q

def bases(h,tree):
    d=2*h+1; m=d-1
    w=(1,)*(h+1)+(-1,)*h
    assert len(tree)==m
    E=[{} for _ in range(d)]; P=[{} for _ in range(d)]
    edges=set()
    adj=[[]for _ in range(d)]
    for i,j in tree:adj[i].append(j);adj[j].append(i)
    for k,(i,j) in enumerate(tree):
        E[i][k]=1;E[j][k]=-w[i]*w[j]
        reached={i}; todo=[i]
        while todo:
            u=todo.pop()
            for v in adj[u]:
                if frozenset((u,v))!=frozenset((i,j)) and v not in reached:
                    reached.add(v);todo.append(v)
        assert j not in reached
        block=reached if sum(w[u]for u in reached)==0 else set(range(d))-reached
        assert sum(w[u]for u in block)==0 and (i in block)!=(j in block)
        q=i if i in block else j
        assert w[q]==-1
        for a in block: P[a][k]=w[q]*E[q][k]
        if w[i]!=w[j]:edges.add(frozenset((i,j)))
    assert all(not sum(w[i]*E[i].get(e,0)for i in range(d)) for e in range(m))
    assert all(not sum(w[i]*P[i].get(e,0)for i in range(d)) for e in range(m))
    assert all(sum(w[i]*P[i].get(e,0)*E[i].get(f,0)for i in range(d))==(e==f)for e,f in product(range(m),repeat=2))
    assert all(not P[i].get(k,0) for i in range(h+1) for k in E[i])
    assert all(P[i].keys() & P[j].keys() for i,j in combinations(range(d),2))
    return E,P,edges

def default_paths(h, steps=None):
    if steps is None:steps=tuple(x%h for x in (0,1,2))
    ps=[]
    for s in steps:
        neg=[h+1+(i+s)%h for i in range(h)]
        ps.append(list(zip(neg,neg[1:]))+[(i,neg[i%h])for i in range(h+1)])
    return ps

def count(h,paths,detailed=False):
    d=2*h+1;n=4*h
    edges=[bases(h,p)[2]for p in paths]
    rawd=rawd_plus=bad2=bad3=0
    for i,j,k in combinations(range(d),3):
        F=(frozenset((i,j)),frozenset((j,k)),frozenset((i,k)))
        s=sum(any(f in E for f in F) for E in edges)
        rawd+=4; rawd_plus+=4*(2**s-1)
        bad2+=4*(s==2);bad3+=4*(s==3)
    repeat_same=repeat_mixed=0
    for i,j in combinations(range(d),2):
        bad=[frozenset((i,j)) in E for E in edges]
        if (i<=h)==(j<=h):
            assert not any(bad)
            repeat_same+=10
        else:
            repeat_mixed+=2*sum(2**(sum(bad)-x)for x in bad)
    result=dict(n=n,distinct_base=rawd,distinct_surcharge=rawd_plus,distinct_two_bad=bad2,distinct_three_bad=bad3,
                repeat_same=repeat_same,repeat_mixed=repeat_mixed,mixed=2*d**3,local=7*(d*d-d),diagonal=10*(h+1)+9*h)
    result['ceiling']=rawd+rawd_plus+repeat_same+repeat_mixed+result['mixed']+result['local']+result['diagonal']
    result['exponent']=math.log(result['ceiling'],n)
    return result

def lin(parts):
    out={}
    for c,H in parts:
        if c:
            for i,v in H.items():
                out[i]=out.get(i,0)+c*v
    return {i:v for i,v in out.items()if v}
def split(f):
    m=max(map(abs,f.values()),default=0)
    return [{i:(1 if v>0 else -1)for i,v in f.items()if abs(v)>k}for k in range(m)]

def items(h,paths):
    d=2*h+1;m=d-1;n=2*m
    w=(1,)*(h+1)+(-1,)*h
    EE,PP,_=zip(*(bases(h,p)for p in paths))
    check_strassen()
    @lru_cache(maxsize=None)
    def x(a,f,g,i,j):
        return {(f*m+u)*n+(g*m+v):p*q for u,p in EE[a][i].items()for v,q in PP[(a+1)%3][j].items()}
    def expand(s,forms):
        assert s in (-1,1)
        for t in product(*(split(f) for f in forms)):
            yield s,t
    for h0 in range(2):
        for i,j,k in combinations(range(d),3):
            for i,j,k in ((i,j,k),(i,k,j)):
                terms=[lin((1,x(a,h0,h0,u,v))for u,v in ((i,j),(j,k),(k,i))) for a in range(3)]
                yield from expand(w[i]*w[j]*w[k],terms)
        for i,j in combinations(range(d),2):
            D=[lin(((w[j],x(a,h0,h0,i,i)),(w[i],x(a,h0,h0,j,j))))for a in range(3)]
            S=[lin(((1,x(a,h0,h0,i,j)),(1,x(a,h0,h0,j,i))))for a in range(3)]
            assert all(abs(q)==1 for H in D for q in H.values())
            if w[i]==w[j]:
                yield from expand(w[i],S)
                yield from expand(w[i],S)
            for a in range(3):
                yield from expand(1,[D[b]if a==b else S[b]for b in range(3)])
        for i in range(h+1,d):
            yield from expand(-1,[x(a,h0,h0,i,i)for a in range(3)])
    for h0,i,j,k in product(range(2),range(d),range(d),range(d)):
        h1=1-h0
        A=lin(((-1,x(0,h0,h0,i,j)),(1,x(0,h1,h0,j,k)),(1,x(0,h0,h1,k,i))))
        B=lin(((1,x(1,h0,h1,j,k)),(1,x(1,h0,h0,k,i)),(1,x(1,h1,h0,i,j))))
        C=lin(((-1,x(2,h1,h0,k,i)),(1,x(2,h0,h1,i,j)),(1,x(2,h0,h0,j,k))))
        assert all(abs(q)==1 for L in (A,B,C)for q in L.values())
        yield from expand(w[i]*w[j]*w[k],[A,B,C])
    pairs=[(0,0),(1,0),(0,1),(1,1)]
    for i,j in product(range(d),repeat=2):
        if i==j and w[i]==1:
            for a,b,c in product(range(2),repeat=3):
                D=[x(0,b,a,i,j),x(1,c,b,i,j),x(2,a,c,i,j)]
                sign=(-1 if c==a else 1)
                yield from expand(1 if a==b==c else sign,D)
                if a==b==c:yield from expand(1,D)
            continue
        for L in zip(U,V,W):
            forms=[lin(((-s if a==2 and f!=g else s,x(a,f,g,i,j))for s,(f,g) in zip(v,pairs))) for a,v in enumerate(L)]
            assert all(abs(q)==1 for H in forms for q in H.values())
            yield from expand(-w[i]*w[j],forms)

def materialize(h,paths,filename):
    counts=0;hsh=hashlib.sha256()
    def line(s,F):
        a=[]
        for f in F:
            b=sorted(f.items())
            assert b and all(abs(v)==1 for _,v in b)
            a.append(str(len(b))+' '+' '.join(str(x)for p in b for x in p))
        return f'{s} 1 '+ ' '.join(a)+'\n'
    tmp=filename+'.body.gz'
    n=4*h
    with gzip.open(tmp,'wb',compresslevel=1)as f:
        for s,F in items(h,paths):
            z=line(s,F).encode();f.write(z);hsh.update(z);counts+=1
    with gzip.open(tmp,'rb')as a,open(filename,'wb')as g:
        with gzip.GzipFile(fileobj=g,filename='',mode='wb',mtime=0,compresslevel=1)as b:
            b.write(f'FMMQ1 {n} {n} {n} {counts}\n'.encode())
            while v:=a.read(1<<20):b.write(v)
    from pathlib import Path
    Path(tmp).unlink()
    return dict(products=counts,body_sha=hsh.hexdigest(),artifact_sha=hashlib.sha256(Path(filename).read_bytes()).hexdigest())

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--h',type=int,nargs='+',default=list(range(4,26)))
    p.add_argument('--materialize')
    a=p.parse_args()
    for h in a.h:
        pa=default_paths(h);r=count(h,pa)
        if a.materialize:r|=materialize(h,pa,a.materialize)
        print(json.dumps(r),flush=True)
if __name__=='__main__':main()
