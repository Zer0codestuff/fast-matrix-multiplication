#!/usr/bin/env python3
"""Matched binary floating-point diagnostics; all stage numerators are exact int64."""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_dense_rne_only_projective_mask_optimal_spectral_debiasing import reduce

def rr(x,p):
    return int(rn_store(np.asarray([x],dtype=np.int64),p)[0])

def evaluate(H,w,K,R,p):
    # Literal main template with a zero in every removed original slot.
    V=R.copy()
    V[::K]=0
    side=int(reduce(R[::K],p))
    main=int(reduce(V,p))
    # Independent zero-free first level: each initial hole has its mate retained.
    n=K//2
    P=R.reshape(-1,K)
    Q=np.empty((len(P),n),dtype=np.int64)
    Q[:,0]=P[:,1]
    Q[:,1:]=rn_store(P[:,2::2]+P[:,3::2],p)
    assert int(reduce(Q.reshape(-1),p))==main
    ret=rr(main+side,p)
    D=2*w*H
    N=9*H//8
    return dict(period=K,removed=w//K,main_count=str(F(main,D)-N),side_count=float(F(side,D)),combined_count=float(F(main+side,D)-N),
                result_count=str(F(ret,D)-N),products=w,additions=(w-w//K-1)+(w//K-1)+1,
                changed_old_bound=(w//K)*K.bit_length())

def trial(H,w,r0,n,s):
    p=H.bit_length()
    rng=np.random.default_rng(s)
    N=9*H//8
    D=2*w*H
    G=F(-3,4)+F(1,8*H)
    E=F(3,2)-F(1,2*H)
    change=F(2,H)*(r0-G) if r0 is not None else F(0)
    rate=abs(change)/(E*(F(1,2)-F(1,2*H))) if r0 is not None else F(0)
    assert 0<=rate<=1
    rows=[]
    for i in range(n):
        X=rng.integers(H,2*H,w,dtype=np.int64)
        if r0 is not None:
            X[rng.random(w)<float(rate)]=2*H-1 if change>0 else H
        Y=rng.integers(H,2*H,w,dtype=np.int64)
        W=X*Y
        Z=int(np.sum(W,dtype=np.int64))
        R=rn_store(W,p)
        bs=int(reduce(R,p))
        rows.append(dict(exact_count=float(F(Z,D)-N),correct_word=str(F(rr(Z,p),D)-N),plain=str(F(bs,D)-N),
                         layouts=[evaluate(H,w,C*H,R,p) for C in (1,2,4)]))
    return dict(H=H,width=w,target_phase=str(r0) if r0 is not None else str(G),
                changed_distribution_rate=str(rate),trials=rows)

def main():
    data=[]
    for a in [(32,1<<20,None,6,4127),(64,1<<21,None,6,17661),(32,1<<20,F(9,8),4,661),
              (32,1<<20,F(3,5),4,119),(32,1<<20,F(-7,5),4,51),(32,1<<20,F(3,4),4,8952)]:
        data.append(trial(*a))
    out=dict(fixtures=data, products=sum(r["width"]*len(r["trials"]) for r in data),
             all_K2_matches=sum(t["layouts"][1]["result_count"]==t["correct_word"] for r in data for t in r["trials"]),
             scope="Finite integer-stage diagnostics, side and zero-free main replay; draws approximate desired probabilities only for nonoriginal inputs.")
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
    for item in data:
        print(item["H"],item["target_phase"],[(t["plain"],[x["result_count"] for x in t["layouts"]],t["correct_word"]) for t in item["trials"]])
    print("matched K=2H",out["all_K2_matches"],"raw products",out["products"])
if __name__=="__main__":main()
