#!/usr/bin/env python3
"""Signed raw products with negative lanes, exact signed int64 RNE and sparse transfer."""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_pure_pairwise_supercritical_shift_covariance import rr

def RN(W,p):return np.sign(W)*rn_store(np.abs(W),p)
def reduce(R,p):
    while len(R)>1:R=RN(R[::2]+R[1::2],p)
    return int(R[0])

def fixture(H,w,target,n,seed,mirror=False):
    m0=F(18225,10000);alpha=1;N=2*round(m0*H/(2*alpha))
    # Control exactly in rational probabilities before converting to the sampling backend.
    py=F(19,20);E=F(3,2)-F(1,2*H)
    px=(1+(F(alpha,H)*(N+target))/(E*E*(2*py-1)))/2
    assert 0<px<1
    K=round(2*m0*H/alpha)
    D=alpha*w*H
    idx=np.arange(0,w//2,K)
    b=len(idx)
    assert w//2-b-1+w//2-1+b+1==w-1
    rng=np.random.default_rng(seed);rows=[]
    p=H.bit_length()
    for _ in range(n):
        X=rng.integers(H,2*H,w,dtype=np.int64)*np.where(rng.random(w)<float(px),1,-1)
        Y=rng.integers(H,2*H,w,dtype=np.int64)*np.where(rng.random(w)<float(py),1,-1)
        raw=X*Y
        if mirror:raw=-raw
        R=RN(raw,p)
        Z=int(np.sum(raw,dtype=np.int64))
        plain=reduce(R,p)
        A=R[:w//2].copy();B=R[w//2:].copy();S=A[idx].copy();A[idx]=0
        assert int(A.sum())+int(B.sum())+int(S.sum())==int(R.sum())
        B[idx]=RN(B[idx]+S,p)
        v1=reduce(A,p);v2=reduce(B,p);q=rr(v1+v2,p);correct=rr(Z,p)
        n0=-N if mirror else N
        rows.append(dict(exact_phase=float(F(Z,D)-n0),reported=str(F(q,D)-n0),plain=str(F(plain,D)-n0),
                         actual_correct=str(F(correct,D)-n0),negative_lanes=int(np.sum(raw<0)),
                         local_centers=[str(F(v1,D//2)-n0),str(F(v2,D//2)-n0)],exact_final=q==v1+v2))
    return dict(H=H,w=w,target=str(target),mirror=mirror,stride=K,n=n,products=n*w,transferred_each=b,fixtures=rows)

def main():
    out=[fixture(*x) for x in [(32,1<<20,F(-3,4),4,7601),(32,1<<20,F(5,4),3,7602),
                              (64,1<<21,F(1),4,7603),(32,1<<20,F(-3,4),3,7604,True),
                              (64,1<<21,F(-5,4),3,7605,True),(32,1<<20,F(151,100),2,7606)]]
    all=[a for f in out for a in f["fixtures"]]
    result=dict(products=sum(f["products"] for f in out),matches=sum(a["reported"]==a["actual_correct"] for a in all),
                cases=len(all),fixtures=out,scope="finite actual signed RNE words, literal membership, no uniform near-boundary claim")
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    for x in out:print(x["H"],x["target"],x["mirror"],[(y["plain"],y["reported"],y["actual_correct"]) for y in x["fixtures"]])
    print("matches",result["matches"],"from",len(all),"after",result["products"],"signed products")
if __name__=="__main__":main()
