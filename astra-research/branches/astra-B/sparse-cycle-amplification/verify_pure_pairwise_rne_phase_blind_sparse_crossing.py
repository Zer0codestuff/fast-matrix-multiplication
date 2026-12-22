#!/usr/bin/env python3
"""Exact power-of-two normalization and full physical main/side replay."""
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_dense_rne_only_projective_mask_optimal_spectral_debiasing import reduce

def rr(x,p):
    return int(rn_store(np.asarray([x],dtype=np.int64),p)[0])

def shape(H):
    C=1<<((H.bit_length()-1)//2)
    K=C*H
    q1=round(F(4*C,9));q2=round(F(4*C,3))
    assert q1 and q2
    pos=np.array([j*K//(q1+q2) for j in range(q1+q2)],dtype=np.int64)
    A=pos[:q1];B=pos[q1:]
    assert len(set(A)|set(B))==q1+q2
    return K,A,B

def exact_identity():
    count=0
    for q in range(1,111):
        for j in range(-19*q,19*q+1):
            a=F(j,q)
            if (a+F(1,2)).denominator==1:continue
            u1=2*((a+F(1,2))//2);u2=2*((a-F(1,2))//2)
            assert (u1+u2)//2+1==a+F(1,2)-(a+F(1,2))%1
            count+=1
    return count

def branch(R,K,idx,p):
    A=R.reshape(-1,K)
    C=A.copy();C[:,idx]=0
    main=int(reduce(C.reshape(-1),p))
    q=len(idx);qpow=1<<(q-1).bit_length()
    if q!=qpow:
        P=np.zeros((len(A),qpow),dtype=np.int64);P[:,:q]=A[:,idx]
    else:P=A[:,idx]
    side=int(reduce(np.asarray(reduce(P,p)),p))
    # Verify exact input identity over integer numerator, before all adds.
    assert int(C.sum())+int(P.sum())==int(R.sum())
    r=idx
    levels=0
    for d in range(1,K.bit_length()):
        levels+=len(set(r>>d))
    changed=len(A)*levels+len(A)-1
    return main,side,changed

def trial(H,w,r0,n,s):
    p=H.bit_length();rng=np.random.default_rng(s);K,A,B=shape(H)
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
        W=X*Y
        Z=int(np.sum(W,dtype=np.int64));R=rn_store(W,p)
        plain=int(reduce(R,p))
        m1,s1,c1=branch(R,K,A,p);m2,s2,c2=branch(R,K,B,p)
        u=rr(m1+m2,p);v=rr(s1+s2,p)
        assert not (u%2 or v%2)
        d=rr((u+v)//2,p)
        out.append(dict(exact_count=float(F(Z,D)-N),plain=str(F(plain,D)-N),
                        main=[str(F(m1,D)-N),str(F(m2,D)-N)],side=[float(F(s1,D)),float(F(s2,D))],
                        correctly_rounded=str(F(rr(Z,p),D)-N), result=str(F(d,D)-N),
                        exact_average_main=u==m1+m2, changed_node_bound=c1+c2,
                        add_upper=(w-1)+c1+c2+(w//K)*(len(A)+len(B)-2)+2*(w//K-1)+3))
    return dict(H=H,width=w,r=str(r0) if r0 is not None else str(G),period=K,q=[len(A),len(B)],rows=out)

def main():
    data=[trial(*x) for x in [(32,1<<20,None,3,111),(32,1<<20,F(5,4),3,112),(64,1<<21,F(1),4,113),
                            (32,1<<20,F(0),3,114),(64,1<<21,F(-5,4),3,115),
                            (64,1<<21,F(3,5),3,116),(32,1<<20,F(151,100),2,117)]]
    for x in data:print(x["H"],x["r"],[(y["plain"],y["result"],y["correctly_rounded"]) for y in x["rows"]])
    rows=[y for x in data for y in x["rows"]]
    result=dict(quantizer_exact_count=exact_identity(),rows=len(rows),matches=sum(y["result"]==y["correctly_rounded"] for y in rows),
                products=sum(x["width"]*len(x["rows"]) for x in data),fixtures=data,
                scope="physical int64 RNE diagnostics, near-threshold failures allowed at fixed H; quantizer proof independent")
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("matches",result["matches"],"from",len(rows),"after",result["products"],"raw products")

if __name__=="__main__":main()
