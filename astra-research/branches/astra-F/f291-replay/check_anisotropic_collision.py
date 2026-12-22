"""Exact anisotropic graph and scaled CRT replay for F291."""
from random import Random
from fractions import Fraction as F
import itertools as it
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f290-replay'))
from check_weighted_substitution import vp,rank,add

def product(x,y,p,L):
    z={}
    for s,a in x.items():
        for t,b in y.items():
            w=s|t
            z[w]=z.get(w,0)+a*b*p**sum(L[i] for i in range(len(L)) if ((s&t)>>i)&1)
    return {j:a for j,a in z.items() if a}

def setweights(L):
    n=2**len(L)
    return [sum(x for i,x in enumerate(L) if (j>>i)&1) for j in range(n)]

def anisot(p,L,B,rng):
    W=setweights(L)
    D=sum(L)
    a=F(5*D,12)
    c=F(7*D,12)
    assert 2*a-c>B
    IX=[i for i,w in enumerate(W) if a<=w<=c]
    piv=rng.sample(IX,2)
    H=[i for i in IX if i not in piv]
    P={i:{j:rng.randrange(-p,p+1) for j in rng.sample(H,5)} for i in piv}
    def pi(x):
        y={i:x.get(i,0) for i in H}
        for z,G in P.items():
            for i,g in G.items():y[i]-=x.get(z,0)*g
        return {i:z for i,z in y.items() if z}
    def err():
        return {j:F(rng.randrange(-p,p+1),p**B) for j in rng.sample(H,3)}
    u=add({0:1},err())
    for i in H:
        assert all(vp(z,p)>0 for z in add(pi(product(u,{i:1},p,L)),{i:-1}).values())
    def bins(z):
        a,b=0,0
        for i,w in sorted(enumerate(L),key=lambda x:-x[1]):
            if (z>>i)&1:
                if W[a]<=W[b]:a|=1<<i
                else:b|=1<<i
        assert (a|b)==z and (a&b)==0 and abs(W[a]-W[b])<=max(L)
        return a,b
    cap=2*(a-B)-max(L)-1
    J=[i for i,w in enumerate(W) if w<=cap]
    M=[];checks=0
    for z in J:
        i,j=bins(z)
        assert max(W[i],W[j])<a-B
        v=product(add({i:1},err()),add({j:1},err()),p,L)
        for k,w in add(v,{z:-1}).items():
            assert vp(w,p)+W[k]>W[z]
            checks+=1
        M.append([F(p)**(W[k]-W[z])*v.get(k,0) for k in J])
    assert rank(M,p)==len(J)
    return {'p':p,'weights':L,'B':B,'band':len(H),'output_minor':len(J),'checks':checks}

def crt(p,L):
    h=len(L)
    N=2**h
    W=setweights(L)
    desc=[]
    for z in range(N):
        vector=[F((-1)**((j^z).bit_count()),p**W[j]) if z&j==z else F(0)
                for j in range(N)]
        assert min(vp(x,p) for x in vector)==-sum(L)
        desc.append(vector)
    for i,j in it.product(range(N),repeat=2):
        comb=[0]*N
        for z in range(N):
            if (i|j)&z==i|j:
                scale=p**(W[i]+W[j])
                comb=[x+scale*y for x,y in zip(comb,desc[z])]
        target=product({i:1},{j:1},p,L)
        assert comb==[target.get(k,0) for k in range(N)]
    return N*N

def main():
    rng=Random(291)
    report=[anisot(p,L,B,rng) for p in (2,3,7) for L,B in
            [([1,1,2,2,3,1,2],1),([3]*7+[4,2],2),([2,3]*4,1)]]
    check=sum(crt(p,L) for p in (2,3,7) for L in ([1,2,3],[2,5,7,9]))
    print(json.dumps({'status':'PASS','CRT_basis_products':check,
                      'anisotropic_fixtures':report},indent=2))

if __name__=='__main__':main()
