"""Scoped exact cross-star flattening and commutator certificates."""
from pathlib import Path
from itertools import product
from random import Random
from collections import defaultdict
import json
from flint import nmod_mat
PR=65521
def make(l):
    R=defaultdict(int)
    # Use the quotient coordinates a_{l-1}=0, attainable by
    # the exact kernel shift a+=c,b-=c in each leg.
    ix={i:j for j,i in enumerate(k for k in range(2*l)if k!=l-1)}
    def ins(*X):
        for i,j,k,c in X:
            if all(t in ix for t in (i,j,k)):R[ix[i],ix[j],ix[k]]+=c
    for w in range(l):
        for z in range(l):
            if w==z:continue
            for d in (0,1):
                v=[d*l+w,d*l+w,(1-d)*l+z]
                for a in range(3):ins((*(v[a:]+v[:a]),1))
        ins((w,w,w,l-1),(l+w,l+w,l+w,l-1))
    return R
def run():
    rr=Random(47122);out=[]
    for l in range(3,14):
        T=make(l);r=2*l-1
        H=nmod_mat([[T[a,b,c]%PR for b,c in product(range(r),repeat=2)]for a in range(r)],PR);assert H.rank()==r
        A=[nmod_mat([[T[i,j,k]%PR for i in range(r)]for j in range(r)],PR)for k in range(r)]
        def gen():
            W=[rr.randrange(PR)for i in range(r)]
            return sum((c*M for c,M in zip(W,A,strict=True)),nmod_mat(r,r,PR)),W
        best=0;Q=None
        for n in range(20):
            X,x=gen()
            if X.rank()!=r:continue
            Y,y=gen();Z,z=gen();I=X.inv();B=Y*I;C=Z*I;W=B*C-C*B
            h=W.rank()
            if h>best:best=h;Q=[x,y,z]
            if h==r:break
        row=dict(l=l,quotient_dim=r,commutator_rank=best,rank_lower=r+(best+1)//2,upper=min(l*(l-1),3*l+1),slices=Q);out.append(row);print({k:v for k,v in row.items()if k!='slices'},flush=True)
    Path('B-E35-BIFLAG-CROSS-STAR-SCOPED-LOWERS.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
