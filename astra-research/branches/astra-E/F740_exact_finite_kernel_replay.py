"""Finite witness replay for F740. Proof is symbolic in the note."""
from itertools import combinations
from math import comb
import json
import numpy as np
from F730_triangular_linear_rank_scout import rank, P

def C(n,p):return comb(n,p) if 0<=p<=n else 0
def wedge(a,b,d,p,L):
    ss=list(combinations(range(d),p));tt=list(combinations(range(d),p+1));D={v:i for i,v in enumerate(tt)}
    K=np.zeros((a*len(tt),b*len(ss)),dtype=np.int64)
    for s,S in enumerate(ss):
        for j in range(d):
            if j in S:continue
            u=D[tuple(sorted(S+(j,)))];e=(-1)**sum(x<j for x in S)
            for i in range(a):
                for h in range(b):K[i*len(tt)+u,h*len(ss)+s]=e*L[i,h,j]
    return K,ss

def detvand(nodes):
    z=1
    for x,y in combinations(nodes,2): z=z*(y-x)%P
    return z

def pol(roots,b):
    f=np.array([1],dtype=np.int64)
    for x in roots:f=np.pad(f,(1,0))-x*np.pad(f,(0,1))
    return np.pad(f,(0,b-len(f)))%P

def gen(a,b,q,p,ss,H,Z):
    # H exterior factor, Z the root coordinates of b(z).
    f=pol([j+1 for j in Z],b);result=np.zeros((b,len(ss)),dtype=np.int64)
    for i,S in enumerate(ss):
        if not(set(H)<=set(S)):continue
        X=set(S)-set(H)
        if set(Z)&X:continue
        ns=[j+1 for j in sorted(X)]
        v=detvand(ns)*(-1)**sum(j>h for j in X for h in H)
        for k in ns:v=v*sum(int(w)*pow(k,j,P)for j,w in enumerate(f))%P
        result[:,i]=v*f%P
    return result.reshape(-1)

def check(a,b):
    q=a+b-1;A=set(range(q));dct={}
    L=np.array([[[pow(l+1,i+j,P)for l in range(q)]for j in range(b)]for i in range(a)])
    for p in range(a,q+1):
        K,ss=wedge(a,b,q,p,L);h=p-a;gens=[]
        for S in ss:
            for H in combinations(S,h):gens.append(gen(a,b,q,p,ss,H,(A-set(S))|set(H)))
        for T in combinations(range(q),p+1):
            for H in combinations(T,h):gens.append(gen(a,b,q,p,ss,H,A-set(T)))
        G=np.array(gens,dtype=np.int64)
        assert not np.any((K@G.T)%P),(a,b,p,'kernel membership')
        rg=rank(G);rk=rank(K)
        assert rg+rk==K.shape[1],(a,b,p,rg,rk)
        assert rk==min(b*C(q,p),a*C(q,p+1)),(a,b,p,rk)
        dct[p]=(rk,rg,len(gens))
    return dct

def fmt(a,b,d,p):
    q=a+b-1
    return sum(C(d-q,j)*min(b*C(q,p-j),a*C(q,p-j+1))for j in range(d-q+1))

def random_caps(a,b):
    rng=np.random.default_rng(740+a*11+b);vals=[]
    for d in range(a+b-1,a+b+2):
        for p in range(d):
            K,_=wedge(a,b,d,p,rng.integers(0,P,size=(a,b,d),dtype=np.int64))
            r=rank(K)
            estimate=fmt(a,b,d,p)
            assert r<=estimate,(a,b,d,p,r,estimate)
            vals.append((d,p,r,estimate))
    return vals

def main():
    out={}
    for a,b in [(2,2),(2,3),(3,2),(2,4),(3,3),(3,4),(4,3),(4,4),(3,5),(5,3),(4,5)]:
        k=check(a,b);r=random_caps(a,b)
        out[(a,b)]=(k,r)
        print(a,b,'kernel grades',len(k),'universal grade tests',len(r),'generic equal',sum(v[-1]==v[-2]for v in r),flush=True)
    json.dump({str(k):v for k,v in out.items()},open('F740-exact-finite-kernel-replay.json','w'),indent=2,sort_keys=True)
if __name__=='__main__':main()
