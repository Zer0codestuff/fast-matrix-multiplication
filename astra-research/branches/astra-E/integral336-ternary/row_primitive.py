#!/usr/bin/env python3
"""Necessary primitive rows/columns for ternary physical gauge; exact mod p kernel tests."""
from pathlib import Path
import math,itertools,hashlib,json
import numpy as np
from fractions import Fraction
H=Path(__file__).resolve().parent
S=H.parents[1]/'astra-D'/'verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json'
P='9d885e9297938ebd085839a833f78a6b38bd0c1ec0976edb9d8e0a213ce6be70'
assert hashlib.sha256(S.read_bytes()).hexdigest()==P
V=np.array(json.loads(S.read_text())['term_factors'],dtype=np.int64).reshape(336,3,8,8)
CY=(V[:,0],V[:,1],V[:,2].transpose(0,2,1))
def rank(A,p):
    A=[list(map(lambda x:int(x)%p,a))for a in A]
    L={};data=[]
    for i,x in enumerate(A):
        for j,y in sorted(L.items()):
            v=x[j]
            if v:x=[(u-v*w)%p for u,w in zip(x,y,strict=True)]
        s=next((k for k,u in enumerate(x)if u),None)
        if s is None:continue
        L[s]=[u*pow(x[s],-1,p)%p for u in x]
        data.append(i)
        if len(L)==len(x):break
    return len(L),data

def exact_span(A,p,x):
    # Collect rows imposing kernel on a primitive integer vector (residue x).
    # If independent, compare exact rational and p-modular *rank*; when ranks
    # differ, at least some mod p kernel classes may not lift; get saturated
    # kernel modulo p by adding exact integer denominator-cleared constraints.
    if not len(A):return True,0,0,[]
    B=[list(map(Fraction,map(int,w)))for w in A]
    I={};rt=[]
    for i,w in enumerate(B):
        for j,v in sorted(I.items()):
            if w[j]:
                c=w[j];w=[a-c*b for a,b in zip(w,v,strict=True)]
        d=next((j for j,z in enumerate(w)if z),None)
        if d is None:continue
        v=w[d];I[d]=[u/v for u in w];rt.append(i)
        if len(I)==8:break
    if len(I)==8:return False,8,8,rt
    # For rank deficient case, saturate the row span at p, carrying exact rows.
    space=[]
    for v in I.values():
        u=[p*math.lcm(*(w.denominator for w in v))for p in v]
        u=list(map(int,u));g=math.gcd(*u);space.append([x//g for x in u])
    T={}
    for a in space:
        while any(a):
            while all(t%p==0 for t in a):a=[t//p for t in a]
            j=next((i for i,t in enumerate(a)if t%p),None)
            if j in T:
                b=T[j];z=a[j]*pow(b[j],-1,p)%p
                a=[(t-z*v)for t,v in zip(a,b,strict=True)]
            else:T[j]=a;break
    # Any modular failure on saturated rows is a rigorous obstruction. If no
    # failure, this is in fact an allowable lift because rank stays full at p.
    assert len(T)==len(I)
    ok=all(sum(a*b for a,b in zip(x,v,strict=True))%p==0 for v in T.values())
    return ok,len(I),len(T),rt if ok else [v for v in T.values()if sum(a*b for a,b in zip(x,v))%p]
def check_axis(Z,p=2):
    X=np.array(list(itertools.product(range(p),repeat=8))[1:],dtype=np.int64)
    R=[]
    for w in X:
        if next(j for j in w if j)!=1:continue # normalize projective nonzero classes
        # vector w pairs with column legs; each matrix supplies its eight columns.
        mask=np.all((w@Z)%p==0,axis=1)
        L=Z[mask].transpose(0,2,1).reshape(-1,8)
        f,d,k,ell=exact_span(L,p,list(map(int,w)))
        R.append(dict(x=w.tolist(),count=int(mask.sum()),ok=f,exact_rank=d,
            active_slots=np.flatnonzero(mask).tolist(),cert=ell))
    return R
if __name__=='__main__':
    data=[]
    for a in range(3):
        L=[]
        for i,z in enumerate([CY[a],CY[(a-1)%3].transpose(0,2,1)]):
            r=check_axis(z)
            s=[x['x']for x in r if x['ok']]
            k=rank(s,2)[0] if s else 0
            print(a,i,len(s),k,flush=True)
            L.append(dict(support_rank=k,classes=r,survivors=s))
        data.append(L)
    (H/'row-primitive-mod2.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
