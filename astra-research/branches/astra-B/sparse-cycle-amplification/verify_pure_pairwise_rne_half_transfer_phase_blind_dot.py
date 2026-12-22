#!/usr/bin/env python3
"""Finite literal gate replay for +/- half-ulp phase transfer, plus count checks."""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_dense_rne_only_projective_mask_optimal_spectral_debiasing import reduce
from verify_pure_pairwise_rne_phase_blind_sparse_crossing import rr, exact_identity

def plan(H,w):
    C=1<<((H.bit_length()-1)//2)
    K=C*H;q=round(F(4*C,9))
    pos=np.array([j*K//q for j in range(q)],dtype=np.int64)
    assert q==len(set(pos))
    b=w//(2*K)*q
    assert (w//2-b-1)+(w//2-1+b)+1==w-1
    return K,pos,b

def trial(H,w,r0,n,s):
    p=H.bit_length();rng=np.random.default_rng(s);K,pos,b=plan(H,w)
    N=9*H//8;D=2*w*H
    G=F(-3,4)+F(1,8*H);E=F(3,2)-F(1,2*H)
    change=F(2,H)*(r0-G) if r0 is not None else F(0)
    rate=abs(change)/(E*(F(1,2)-F(1,2*H))) if r0 is not None else F(0)
    assert 0<=rate<=1
    out=[]
    for i in range(n):
        X=rng.integers(H,2*H,w,dtype=np.int64)
        if r0 is not None:X[rng.random(w)<float(rate)]=2*H-1 if change>0 else H
        Y=rng.integers(H,2*H,w,dtype=np.int64)
        W=X*Y;Z=int(np.sum(W,dtype=np.int64));R=rn_store(W,p)
        plain=int(reduce(R,p))
        A=R[:w//2].reshape(-1,K).copy();B=R[w//2:].reshape(-1,K).copy()
        S=A[:,pos].copy();A[:,pos]=0
        T=B[:,pos]+S
        # The split is exact at the symbolic leaf inventory, before receiver seed RN.
        assert int(A.sum())+int(B.sum())+int(S.sum())==int(R.sum())
        B[:,pos]=rn_store(T,p)
        v1=int(reduce(A.reshape(-1),p));v2=int(reduce(B.reshape(-1),p))
        q=rr(v1+v2,p)
        out.append(dict(exact_count=float(F(Z,D)-N),plain=str(F(plain,D)-N),
                        main=[str(F(v1,D//2)-N),str(F(v2,D//2)-N)],transferred_lanes=b,
                        correct=str(F(rr(Z,p),D)-N),result=str(F(q,D)-N),exact_final=q==v1+v2,
                        adds=w-1,depth_bound=w.bit_length()))
    return dict(H=H,width=w,r=str(r0) if r0 is not None else str(G),period=K,q=len(pos),rows=out)

def main():
    data=[trial(*x) for x in [(32,1<<20,None,3,111),(32,1<<20,F(5,4),3,112),(64,1<<21,F(1),4,113),
                            (32,1<<20,F(0),3,114),(64,1<<21,F(-5,4),3,115),
                            (64,1<<21,F(3,5),3,116),(32,1<<20,F(151,100),2,117)]]
    for x in data:print(x["H"],x["r"],[(y["plain"],y["result"],y["correct"]) for y in x["rows"]])
    rows=[y for x in data for y in x["rows"]]
    result=dict(quantizer_exact_count=exact_identity(),rows=len(rows),matches=sum(y["result"]==y["correct"] for y in rows),
                products=sum(x["width"]*len(x["rows"]) for x in data),fixtures=data,
                scope="physical finite replay, each raw product used once, true one-depth tree, no uniformity at phase edges")
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("matches",result["matches"],"from",len(rows),"after",result["products"],"raw products")
if __name__=="__main__":main()
