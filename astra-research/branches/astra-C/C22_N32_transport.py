"""Probe corresponding second boundary of the user's six-cut 26×32×32 scheme."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
import gzip, json, sys, gc
import numpy as np
from lita_multi_cut import square,ref
from lita_transport_bridge import move,move_cut,patch
from lita_exact_block_rank import read,write,dense,normalize,BASE,OLD
from C22_targeted_second_border import check
from C22_pencil_fallback import run_pencil
from lita_triangle_bridge import tensor
from construct import Scheme

filename='26x32x32_m13370_Q.txt.gz';obj=json.load(gzip.open(OLD/'recipes.json.gz','rt'))[filename]
n=obj['n'];d=n//2;off=16*comb(d+1,3)+12*d*(d-1)-6

def site_ids(r):return [off+26*r+i for i in [14,16,15,23,0]]

def pencil_patch(S,r):
    ind={int(j):i for i,j in enumerate(S.ids)}; ids=site_ids(r)
    if not set(ids).issubset(ind):return None,dict(site=r,missing=sorted(set(ids).difference(ind)))
    V=[]
    for i in [ind[j] for j in ids]:
        w=S.weights[i];Z=[]
        for ax in [2,0,1]:
            v=S.factors[ax][i].ravel();y,q=normalize({int(k):int(v[k]) for k in np.flatnonzero(v)});w*=q;Z.append(y)
        V.append((w,*Z))
    Y,dims,status=run_pencil(V);J=dict(site=r,local_dims=dims,status=status)
    if not Y:return None,J
    assert tensor(V)==tensor(Y)
    W=[(w,b,c,a) for w,a,b,c in Y];keep=[i for i,j in enumerate(S.ids) if j not in ids];Z=[]
    for j in range(3):
        u=S.factors[j];s=u.shape[1:];pad=np.zeros((len(W),int(np.prod(s))),dtype=np.int64)
        for k,r in enumerate(W):
            for i,v in dense(r[1+j]).items():pad[k,i]=v
        Z.append(np.concatenate([u[keep],pad.reshape(len(W),*s)]))
    low=min(0,min(S.ids));return Scheme(Z,[S.weights[i] for i in keep]+[w[0] for w in W],np.r_[S.ids[keep],range(low-len(W),low)]),J

if __name__=='__main__':
    V=[];S=square(ref,n);Q=None
    for i,o in enumerate(obj['steps'],1):
        old_rank=S.rank
        if i==8 and Q is not None:
            ax,k,sd=o['cut'];piv=o['pivots'] if o.get('square_ids') else S.ids[o['pivots']].tolist()
            Q=move_cut(S,Q,ax,k,sd,piv)
        S,_=move(S,None,o)
        if i==5:
            Q=patch(S,site_ids(2));V.append(dict(step=i,site=2,possible=Q is not None))
            if Q is None:Q=S
            W,s=pencil_patch(Q,3);print('after raw five cuts',Q.rank,s,flush=True);V.append(dict(step=i,**s))
            if W is not None:Q=W
            del W;gc.collect()
        print('baseline',i,old_rank,'→',S.rank,'alternative',None if Q is None else Q.rank,flush=True)
    assert S.rank==obj['rank']
    f=OLD/'schemes'/filename
    for u in [2,3]:
        z=check(f,list(map(int,S.ids)),u);print({k:v for k,v in z.items() if k not in ('raw_terms','replacement')},flush=True);V.append(z)
    if Q is not None:
        name='x'.join(map(str,Q.shape))+f'_m{Q.rank}_C22_N32_both_raw_Q.txt.gz';Q.write(BASE/name)
        V.append(dict(alternate=name,rank=Q.rank));print(name,flush=True)
        with (BASE/'C22-N32-both-ids.json').open('x') as q:json.dump(list(map(int,Q.ids)),q)
    with (BASE/'C22-N32-two-border-probe.json').open('x') as o:json.dump(V,o,default=str,indent=2);o.write('\n')
