#!/usr/bin/env python3
"""Standalone row-oriented verification of the vertical coefficient charts."""
import itertools as I
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def rank(words):
    p={}
    for w in words:
        while w:
            j=w.bit_length()-1
            if j in p:w^=p[j]
            else:p[j]=w;break
    return len(p)

def check(T,D):
    r=len(T);D=[int(x)for x in D];assert len(set(D))==len(D) and max(D)<4096
    n=4;g=16;J=[0]*(g**3);C=[0]*(g**3);tar=[0]*(g**3)
    for i,j,k in I.product(range(n),repeat=3):tar[(16*(4*i+j)+4*j+k)*16+4*k+i]=1
    def ind(i,j,k):return (i*16+j)*16+k
    for p,A in enumerate(T):
        H=[[i for i in range(16)if a>>i&1]for a in A]
        for i,j,k in I.product(*H):C[ind(i,j,k)]+=1
        for m in range(3):
            X=H[:];X[m]=range(16)
            for i,j,k in I.product(*X):J[ind(i,j,k)]|=1<<(48*p+16*m+(i,j,k)[m])
    assert all((u-v)%2==0 for u,v in zip(C,tar))
    z=0
    for i in D:z^=J[i]
    assert z==0 and sum((C[i]-tar[i])//2 for i in D)%2==1
    rr=rank(J);assert rr=={47:2117,48:2159}[r]
    # Use a different pair of rescaling generators from the constructor.
    G=[]
    for i,(a,b,c) in enumerate(T):G.extend([(a|(c<<32))<<(48*i),((b<<16)|(c<<32))<<(48*i)])
    for d,i,j in I.product(range(3),range(4),range(4)):
        u=0
        for p,(a,b,c) in enumerate(T):
            X=(a,b,c)
            for z in range(4):
                if X[d]>>(4*j+z)&1:u|=1<<(48*p+16*d+4*i+z)
                q=(d-1)%3
                if X[q]>>(4*z+i)&1:u|=1<<(48*p+16*q+4*z+j)
        G.append(u)
    assert all(((a&b).bit_count()%2==0)for a in G for b in J)
    g=rank(G);assert g=={47:139,48:141}[r]
    if r==48:
        a,b,c=T[47];d,q,e=T[9];u,v,w=T[39]
        assert (u,q,e)==(a,b,c^w) and len({0,a,d})==len({0,b,v})==len({0,c,w})==3
        for k,m,x,l,h,y in [(47,0,d,9,2,c),(47,1,v,39,2,c),(9,0,a,47,2,e),(39,1,b,47,2,w)]:
            G.append((x<<(48*k+16*m))^(y<<(48*l+16*h)))
        assert all((a&b).bit_count()%2==0 for a in G[-4:]for b in J)
    assert rank(G)==48*r-rr
    return (len(T),rr,g,rank(G),len(D))

def main():
    S=json.loads((ROOT/'vertical-masks.json').read_text());W=json.loads((ROOT/'native47.json').read_text());Q=json.loads((ROOT/'anneal-smooth.json').read_text())
    D={o['name']:o['dual']for o in W};D['anneal48']=Q['carry_dual'];assert set(D)==set(S)
    for key,val in S.items():print(key,*check(val,D[key]))
    print('PASS 28672 exact Brent positions and seven full tangent/carry certificates')
if __name__=='__main__':main()
