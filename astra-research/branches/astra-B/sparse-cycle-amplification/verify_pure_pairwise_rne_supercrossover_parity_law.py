#!/usr/bin/env python3
"""Large-anchor fixed-grid interval invariance and pure RNE diagnostics."""
from collections import Counter
import json
from pathlib import Path
from random import Random
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store


def round_grid_int(x,g):
    q,r=divmod(x,g)
    return (q+int(2*r>g or (2*r==g and q&1)))*g


def interval_checks():
    rng=Random(51349671)
    counts=0;arcs=0;paths=0
    for root in (16,32,64):
        for S in (4,8,16):
            gs=[root//8,root//4,root//2,root]
            for p in range(8):
                # Include arbitrary grid offsets from disjoint siblings.
                addends=[rng.randrange(10*g,30*g) for g in gs]
                def f(y):
                    for z,g in zip(addends,gs):
                        y=round_grid_int(y+z,g)
                    return y//root
                Y=range(S*root)
                actual=[f(y) for y in Y]
                assert all(a<=b for a,b in zip(actual,actual[1:]))
                assert all(f(y+2*root)==actual[y]+2 for y in Y)
                counts+=len(actual)
                hist=Counter(z%S for z in actual)
                for k in range(S):
                    assert hist[k]==hist[(k+2)%S]
                    # Number of monotone residue preimage components on linear interval.
                    blocks=sum(v%S==k and (i==0 or actual[i-1]%S!=k) for i,v in enumerate(actual))
                    assert blocks<=2
                    arcs+=1
                paths+=1
    return dict(pinned_paths=paths,integer_shift_checks=counts,interval_residue_checks=arcs)


def actual(p,w,trials):
    H=1<<(p-1)
    rng=np.random.default_rng(4134961+w+p)
    err=[]
    odds=0
    for k in range(0,trials,8):
        n=min(8,trials-k)
        X=rng.integers(H,2*H,(n,w),dtype=np.int64)
        Y=rng.integers(H,2*H,(n,w),dtype=np.int64)
        W=X*Y
        T=W.sum(axis=-1)
        U=rn_store(W,p)
        while U.shape[1]>1:
            U=rn_store(U[:,::2]+U[:,1::2],p)
        den=2*H*w
        err.extend(((U[:,0]-T)/den).tolist())
        odds+=int(np.sum(U[:,0]//den%2))
    E=np.array(err)
    return dict(p=p,H=H,w=w,H_over_sqrt_w=H/np.sqrt(w),H_over_w=H/w,trials=trials,
                products=w*trials,mean=float(E.mean()),variance=float(E.var()),odd=odds/trials)


if __name__=='__main__':
    data=dict(interval_witness=interval_checks(),
              pure_diagnostics=[actual(p,w,n) for p,w,n in ((9,8192,768),(10,16384,768),(11,32768,768))])
    s=json.dumps(data,indent=2,sort_keys=True)+'\n'
    Path('PURE-PAIRWISE-RNE-SUPERCROSSOVER-PARITY-LAW-REPLAY.json').write_text(s)
    print(s,end='')
