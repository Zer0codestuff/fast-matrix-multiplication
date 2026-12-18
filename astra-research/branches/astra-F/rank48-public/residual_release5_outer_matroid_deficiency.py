#!/usr/bin/env python3
'''Matroid union projection-rank certificates for five released anchors.'''
from residual_release4_outer_matroid_deficiency import spaces,T2
from itertools import product
from collections import Counter
from pathlib import Path
import sys,json,time
D=Path(__file__).resolve().parent

def one(E,cap):
    ds=tuple(max(q[i] for q in E).bit_length() for i in range(3))
    rows=[spaces(d) for d in ds];T0=Counter();bad=[];minhist=Counter();start=time.monotonic()
    bas=[]
    for i,d in enumerate(ds):
        H={}
        for U in rows[i]:
            X={0:0};B=[]
            for v in U+tuple(1<<j for j in range(d)):
                if v not in X:
                    j=len(B);B.append(v);X.update({u^v:w^(1<<j) for u,w in X.items()})
            assert len(B)==d;H[U]=X
        bas.append(H)
    for U in product(*rows):
        dims=tuple(len(v).bit_length()-1 for v in U)
        e=sum(any(q[i] not in U[i] for i in range(3)) for q in E)
        v0=sum(dims)+e;k=cap-1-v0
        T0[k]+=1
        if k<0:continue
        idx=[p for p in product(*(range(d) for d in ds)) if any(x>=d for x,d in zip(p,dims))]
        P=[bas[i][U[i]] for i in range(3)]
        def t(a,b,c):
            x,y,z=P[0][a],P[1][b],P[2][c]
            return sum((((x>>i)&(y>>j)&(z>>k))&1)<<l for l,(i,j,k) in enumerate(idx))
        Q=T2(t(*q) for q in E)
        if not Q:dist=0
        elif k==0:dist=1
        else:
            D0={t(*q) for q in product(*(range(1,1<<d) for d in ds))}
            if Q in D0:dist=1
            elif k==1:dist=2
            elif any(Q^r in D0 for r in D0):dist=2
            elif k==2:dist=3
            else:
                two={x^y for x,y in product(D0,repeat=2)}
                if any(Q^x in two for x in D0):dist=3
                elif k==3:dist=4
                elif any(Q^x in two for x in two):dist=4
                else:
                    assert k==4;dist=5
        minhist[dist]+=1
        if dist<=k:bad.append({'U':U,'old_excluded':e,'budget':k,'distance':dist})
    print('outer dimensions',ds,'target union rank',cap,'budget histogram',sorted(T0.items()),'distance cap histogram',sorted(minhist.items()),'survivors',len(bad),'seconds',round(time.monotonic()-start,2),flush=True)
    for b in bad[:16]:print(b)
    return {'cap':cap,'bad':bad,'budget_hist':dict(T0),'distance_capped_hist':dict(minhist)}

def main():
    n='4x4x4_48_201';J=json.loads((D/(n+'_frozen_anchor_peeling_upto5.json')).read_text());IX=dict(zip(J['frozen_ids'],J['label_triples']));O=json.loads((D/(n+'_release5_binary_orbits.json')).read_text())
    Q=[]
    for r in O:
        I=r['representative'];TX=[IX[i] for i in I];U=[sorted({q[i] for q in TX}) for i in range(3)]
        E=[tuple(1<<U[i].index(q[i]) for i in range(3)) for q in TX]
        print('release5 rep',I,'orbit size',r['size'],'edges',E,flush=True)
        z=one(E,min(sum(r['quotient_dims']),10));Q.append({'representative':I,'outer':E,**z})
    (D/(n+'_release5_outer_matroid_deficiency.json')).write_text(json.dumps(Q,separators=(',',':'))+'\n')
if __name__=='__main__':main()
