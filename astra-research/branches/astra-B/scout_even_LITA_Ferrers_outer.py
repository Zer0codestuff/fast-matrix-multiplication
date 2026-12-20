"""Matched even Ferrers flag prices on fixed-shape three-level width transfers."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
import sys,json,time
import numpy as np
from scipy.optimize import linear_sum_assignment
from scout_even_LITA_shared_star_outer import rank_even,local,leaves,HERE,E,RULES,winograd_certificate,ROOT,read,check,support
from E35_even_star_tradeoff import candidates


@lru_cache(maxsize=60000)
def price(d,W):
    n=2*d;assert all(a>=b for a,b in zip(W,W[1:],strict=False));k=sum(h<=w for h,w in enumerate(W[:d-1],1));W=W[:k]
    if not W:return 0,(),(),()
    v=[sum(w>=a for w in W)for a in range(d,max(W)+1)];U=2*sum(min(w,d-1)for w in W);boundary=int(k==d-1 and min(W)>=d-1)
    if not v:return U+boundary,W,(),(U,0,0,boundary)
    C=np.array([[(q-2)*int(1<=j<=q)for j in range(d)]+[0,0]for q in v],dtype=np.int64);a,b=linear_sum_assignment(C,maximize=True);assert list(a)==list(range(len(v)))
    lower=0;cross=0
    for q,j in zip(v,b,strict=True):
        if j>=d:lower+=q;continue
        lower+=q-int(1<=j<=q);cross+=(q-1)*int(1<=j<=q)
    return U+lower+cross+boundary,W,tuple(int(j)for j in b),(U,lower,cross,boundary)


@lru_cache(maxsize=60000)
def rectangle(d,W):
    if not W or not max(W):return 0
    return max(max(q[0]for q in candidates(d,sum(x>=w for x in W),w))for w in set(W)if w)


def calc(L,T,W):
    K=tuple(min(max(W[i][a]for a,b in T[i]),max(W[i][b]for a,b in T[i-1]))for i in range(3));_,base,_=local(L,T,W)
    if K!=(K[0],)*3 or K[0]%2 or K[0]<8:return base,base,None,None
    n=K[0];d=n//2;R=rank_even(n);V=[];X=[];n2=0;n3=0
    for i,G in enumerate(T):
        h=(i+1)%3;P=tuple(n-min(n,max(W[h][b]for a,b in G if j<W[i][a]))for j in reversed(range(n)));Q,K0,U,M=price(d,P);u=rectangle(d,P);n2+=u;n3+=Q;V.append((i,K0,U,M,u));X.append(P)
    old=min(base,R-n2);new=min(base,R-n3)
    return old,min(old,new),dict(leaf=K,full=base,rectangular=R-n2,ferrers=R-n3,raw_profiles=X,flag_plan=V)if new<old else None,(sum(map(len,[Z for Z in X if len(set(Z)-{0})>1]))>0)


def variants(W):
    return sorted({tuple(W),*[tuple(x-(k==i)+(k==j)for k,x in enumerate(W))for i,j in product(range(len(W)),repeat=2)if i!=j and W[i]>1 and W[j]+1<=max(W)+1]})


def run(nseed=120):
    t0=time.monotonic();L=leaves();P=HERE/'B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json';J=json.loads(P.read_text());J0=json.loads((HERE/'B-EVEN-LITA-SHARED-STAR-MASK-OUTER-cap96-cross2.json').read_text());base={tuple(x['sorted_shape']):x['rank']for x in J0['results']};
    for X in J['results']:
        h=tuple(X['sorted_shape']);base[h]=min(X['rank'],base.get(h,L[h]))
    lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    shapes={x['file']:tuple(x['shape'])for x in json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text())}
    samp=[X for X in J['results']if X['outer']not in ('Strassen','Winograd')];samp=sorted(samp,key=lambda x:(-x['gain'],x['sorted_shape']));samp=samp[:nseed];memo={};visited=set();n0=0;n1=0;n2=0;n3=0;allwins={}
    for x in samp:
        f=x['outer'];D=x['shape'];S=tuple(x['sorted_shape']);W=x['widths'];base0=base.get(S,L[S]);A=allwins.setdefault(S,[base0,base0,None]);
        if f not in memo:
            G=lib[f];A0=shapes[f];assert tuple(map(len,W))==A0;T=tuple(tuple(tuple(F(str(v))for v in V)for V in W)for W in read(A0,G));check(T,A0);memo[f]=support(T,A0)
        V=memo[f];cand=[variants(w)for w in W];
        for K in product(*cand):
            tag=f,K
            if tag in visited:continue
            visited.add(tag);assert tuple(map(sum,K))==tuple(D);Z=[calc(L,T,K)for T in V];a=sum(z[0]for z in Z);b=sum(z[1]for z in Z);A[0]=min(A[0],a);n0+=1;n1+=any(z[3]for z in Z);n2+=bool(b<a);n3+=sum(z[2] is not None for z in Z)
            if b<A[1]:A[1]=b;A[2]=dict(shape=D,widths=K,outer=f,stencil_control=a,repairs=[(j,z[2])for j,z in enumerate(Z)if z[2]],local_prices=[z[:2]for z in Z]);
    R=[]
    for S,(old,r,doc)in allwins.items():
        if r<old and doc and doc['repairs']:R.append(dict(sorted_shape=S,old=old,rank=r,gain=old-r,**doc));print('win',S,old,r,doc['outer'],flush=True)
    R.sort(key=lambda z:(-z['gain'],z['sorted_shape']));L0=dict(seed_source=P.name,completed_sources=J['completed_sources'],seed_count=len(samp),cases=n0,valid_nonrectangular_seen=n1,ferrers_advantage_same_stencil=n2,improved_leaves=n3,strict=len(R),results=R,seconds=time.monotonic()-t0,scope='same quoted three-level widths, full leaf closure and optimistic inscribed-rectangle baseline for each even term; two-level prior included; fixed-shape unit thickness transfers around current catalog winners')
    (HERE/f'B-EVEN-LITA-SHARED-STAR-FERRERS-OUTER-{nseed}.json').write_text(json.dumps(L0,indent=2)+'\n');print({k:v if k!='results'else v[:8]for k,v in L0.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 120)
