#!/usr/bin/env python3
"""Compute the exact ragged Pan construction cost, on verified integral small outers."""
from pathlib import Path
import math,sys,json
from functools import lru_cache
from itertools import product, permutations
from collections import defaultdict
import numpy as np
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral-rectangular'))
from compare import prior,load,parse,orient,sh,CAT
from adaptive_control import role,widths
from paired import primitive,keep
STATES=((1,0),(0,1),(1,1))
TRIPLES=[(i,j,k)for i,j,k in product(range(3),repeat=3)
    if ((STATES[i][0] and STATES[j][0]) or (STATES[j][1] and STATES[k][1]))
    and ((STATES[j][0] and STATES[k][0]) or (STATES[k][1] and STATES[i][1]))
    and ((STATES[k][0] and STATES[i][0]) or (STATES[i][1] and STATES[j][1]))]
@lru_cache(None)
def kernel(x,y):
    # x=(a,b,c); y=(d,e,f), so the second product uses (j,k,i).
    y=(y[2],y[0],y[1])
    g=[min(l,r)for l,r in zip(x,y)]
    best=(math.prod(x)+math.prod(y),(0,0,0))
    for f in product(*[(0,c)for c in g]):
        a,b,c=f
        blocks=[(i-o,j-o,o)for i,j,o in zip(x,y,f)]
        q=sum(blocks[0][i]*blocks[1][j]*blocks[2][k]for i,j,k in TRIPLES)+a*b+b*c+c*a
        if q<best[0]:best=q,f
    return best
@lru_cache(None)
def pairbest(x,y):
    a=kernel(x,y);b=kernel(y,x)
    if a<=b:return (*a,False)
    return (*b,True)
def match(sh,C):
    pair={}
    singles=[C[tuple(sorted(t))]for t in sh];price=sum(singles)
    n=len(sh)
    for i in range(n):
        for j in range(i+1,n):
            v=pairbest(sh[i],sh[j]);s=singles[i]+singles[j]-v[0]
            if s>0:pair[i,j]=(s,v)
    @lru_cache(None)
    def rec(k):
        if not k:return 0,()
        le=k&-k;u=le.bit_length()-1;k^=le
        ans=rec(k)
        for v in range(u+1,n):
            if k>>v&1 and (u,v)in pair:
                c,Z=pair[u,v];q,R=rec(k^(1<<v))
                if q+c>ans[0]:ans=q+c,((u,v,Z),)+R
        return ans
    q,v=rec((1<<n)-1);return price-q,v,price

def simultaneous(Z,axis,G):
    G=np.asarray(G,dtype=np.int64)
    I=np.rint(np.linalg.inv(G)).astype(np.int64)
    assert np.array_equal(G@I,np.eye(len(G)))
    U,V,W=Z
    # Outer isotopy: with physical A mapped by S_0,A,S_1^{-1}, each
    # outgoing row covector gets S^T, incoming column covector S^{-T}.
    if axis==0:return [G.T@U,V,I@W]
    if axis==1:return [U@I.T,G.T@V,W]
    return [U,V@I.T,W@G]

def physical_profiles(Z,a,many=False):
    L,R=role(Z,a);m=L.shape[1];r=len(L)
    ans={(tuple(tuple(int(u)for u in z)for z in B))for B in [L,R]}
    # Return raw support masks; max clipping only after mode widths chosen.
    return L,R
def W0(w,L,R):return tuple(np.minimum(np.max(w*L,axis=1),np.max(w*R,axis=1)).tolist())
def width_options(n,s,regime,choices=None):
    if regime=='local':
        return [v for v in widths(n,s)if max(v)-min(v)<=2]
    if regime=='balanced':return [v for v in widths(n,s)if max(v)-min(v)<=1]
    return list(widths(n,s))
def profiles(Z,n,regime):
    F=[]
    for a in range(3):
        L,R=physical_profiles(Z,a)
        v=width_options(n,L.shape[1],regime)
        D={}
        for w in v:D.setdefault(W0(np.asarray(w),L,R),w)
        F.append(tuple(D.items()))
    return F

def compact(A):
    return [tuple(map(tuple,t.reshape(len(t),-1).tolist()))for t in A]
def main():
    cap=36;nset=list(map(int,sys.argv[1:]))or [18,22,26,28]
    data=load()
    own=[((8,8,8),336,'D1047'),((8,12,12),720,'D1071'),((8,16,16),1248,'D1069'),((12,16,16),1824,'D1069'),((16,16,20),2928,'D1069')]
    for n in range(4,cap+1,4):
        d=n//2+1;r=2*(d**3-d)//3+2*d**3+7*d*d;own.append(((n,)*3,r,'signed Pan'))
    C,K=prior(cap,data,own)
    target={n:C[(n,)*3]for n in nset}
    # The unpaired public comparator should include standard paired Pan doubling.
    for n in nset:
        q=(n+1)//2
        target[n]=min(target[n],C[(q,)*3]+3*(q**3+3*q*q))
    ans={n:dict(n=n,rank=target[n],plan=None,timed=0,unpadded_price=None)for n in nset}
    out={};allow=[r for r in data if 2<=min(r['format'])<=max(r['format'])<=3 and r['rank']<=15]
    for r in allow:
        try:V=parse(r)
        except (ValueError,AssertionError,IndexError):continue
        if V is None:continue
        s=tuple(r['format'])
        for t in sorted(set(permutations(s))):
            Z=orient(V,s,t)
            for n in nset:
                spec=ans[n]
                opts=profiles(Z,n,'all' if max(t)==2 else 'local')
                for A,B,H0 in product(*opts):
                    q=tuple(zip(A[0],B[0],H0[0]))
                    z,M,base=match(q,C)
                    spec['timed']+=1
                    if M and z<spec['rank']:
                        p=dict(source=r['file'],shape=t,format=n,widths=[A[1],B[1],H0[1]],inner=q,paired=M,before_pair=base,rank=z)
                        spec.update(rank=z,plan=p,unpadded_price=base)
                        print('STRICT',n,z,p,flush=True)
            print('outer',r['file'],t,[(n,ans[n]['rank'])for n in nset],flush=True)
    file=H/('ragged-pan-'+('-'.join(map(str,nset)))+'.json');file.write_text(json.dumps(dict(target=target,comparison=ans,cap=cap,source_sha=sh(CAT)),indent=2)+'\n')
    print(file,sh(file),flush=True)
if __name__=='__main__':main()
