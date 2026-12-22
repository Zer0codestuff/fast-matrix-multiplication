#!/usr/bin/env python3
"""Exact mixed-grid mean and transport checks, plus finite physical diagnostics."""
from fractions import Fraction as F
import itertools
import json
from pathlib import Path
import numpy as np
from verify_pure_pairwise_interior_critical_law_wasserstein_flow import step,W1


def rn_flat(x,g):
    v=x/g
    a=v.__floor__()
    z=v-a
    return (a+int(2*z>1 or (2*z==1 and a%2==1)))*g


def alternating(x):
    k=int(2*x)
    assert 2*x==k
    return 0 if k%2==0 else (-1 if k%4==3 else 1)


def correction(x,b):
    return x-b*alternating(x)/2 if x<0 else x


def exact():
    cases=0;bad=0;shift_checks=0
    for i,gy,gx,gout,p in itertools.product(range(-24,25),[F(1,2),F(1)],
           [F(1,2),F(1)],[F(1,2),F(1)],range(2)):
        x=i*gx
        if (x<0)!=(gx==F(1,2)):continue
        if gout==1 and x<0 and gy==F(1,2):continue  # both lower cannot give upper
        if gout==F(1,2) and x>=0 and gy==1:continue # both upper cannot give lower
        Ys=[(n+32*((gy==1)*2-1))*gy for n in range(p,16,2)]
        a=[(x+y)/2 for y in Ys]
        values=[rn_flat(z,gout) for z in a]
        bias=sum(v-z for v,z in zip(values,a))/len(a)
        t=alternating(x) if x<0 else 0
        target=-F((-1)**p*t,4) if gy==1 else 0
        assert bias==target
        if bias:bad+=1
        if gout==F(1,2):
            assert sum(map(alternating,values))==0
        cases+=1
    pts=[F(j,2) for j in range(-48,0)]+[F(j) for j in range(25)]
    for x,y,p,q in itertools.product(pts,pts,[F(-7,10),F(-1,4),F(0),F(1,2),F(7,10)],
               [F(-7,10),F(-1,4),F(0),F(1,2),F(7,10)]):
        a,b,c=(correction(x,r)-correction(y,r) for r in [p,q,(p+q)/2])
        assert (abs(a)+abs(b))/2==abs(c)
        assert abs(c)>=F(3,10)*abs(x-y)
        shift_checks+=1
    return dict(shape_mean_cases=cases,nonzero_uncorrected_means=bad,
                exact_weighted_symmetrizations=shift_checks)


def physical(H,ratio):
    # Choose endpoint shifts for the same finite mean phase as H=1 mod5.
    yl=(6*H+4)//5
    delta=5*yl-6*H-4
    choices=[(abs(A)+abs((-5*delta-32*A)//25),A,(-5*delta-32*A)//25) for A in range(-20,21)
             if (-5*delta-32*A)%25==0]
    _,xs,ys=min(choices)
    X=np.arange(H,3*H//2+xs,dtype=np.int64)
    Y=np.arange(yl+ys,2*H,dtype=np.int64)
    mu=(X[0]+X[-1])*(Y[0]+Y[-1])/(4*H*H)
    W=X[:,None]*Y[None,:]
    G=np.where(W<2*H*H,H,2*H)
    Q,R=W//G,W%G
    V=(Q+((2*R>G)|((2*R==G)&(Q%2==1))))*(G//H)
    lo=int(V.min())
    P=np.bincount(V.ravel()-lo).astype(float)/W.size
    w=round((H/ratio)**2)
    assert w>0 and w&(w-1)==0
    for _ in range(w.bit_length()-1):
        lo,P=step(lo,P,"physical",H)
    K=(lo+np.arange(len(P)))/2-H
    e=float(P@K)
    r=dict(H=H,w=w,ratio=ratio,mean_macro_count=H*(mu-2)/2,mean_count=e,
             var_count=float(P@((K-e)**2)),p_zero=float(P[K==0].sum()),census_pairs=W.size)
    return (lo-2*H,P),r


def main():
    out=dict(exact=exact(),physical=[])
    for ratio in [.25,.5,1]:
        prev=None
        for H in [64,128,256,512]:
            v,r=physical(H,ratio)
            if prev is not None:r['W1_prev_count']=W1(prev,v)/2
            prev=v
            out['physical'].append(r)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps(out,indent=2))

if __name__=="__main__":main()
