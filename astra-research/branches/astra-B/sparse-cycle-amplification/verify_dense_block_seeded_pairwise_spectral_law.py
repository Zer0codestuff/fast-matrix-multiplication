#!/usr/bin/env python3
"""Finite stored-input spectral diagnostics and exact parity-tree maxima."""
from fractions import Fraction
from math import log2,sqrt
import json
from pathlib import Path
import numpy as np

from verify_actual_left_to_right_dot_rne import rn_store


def highest():
    A=[(Fraction(0),Fraction(2,3)),(Fraction(0),Fraction(1,3))]
    out=[]
    for h in range(1,14):
        B=[]
        for parent in (0,1):
            terms=[]
            for j in (0,1):
                m,p=A[j]
                terms.append((m,p*p/2))
            if not parent:
                u,a=A[0];v,b=A[1]
                terms.append(((u+v+1)/2,a*b))
            mx=max(m for m,p in terms)
            B.append((mx,sum((p for m,p in terms if m==mx),Fraction(0))))
        p=B[0][1]
        speed=(log2(p.denominator)-log2(p.numerator))/(1<<h)
        assert abs(float(B[0][0])-h/3)<1.0 and speed<3
        out.append(dict(depth=h,max_error=str(B[0][0]),log2_reciprocal_max_mass_per_leaf=speed))
        A=B
    return out


def spectra(n,b,L,p,reps,seed):
    H=1<<(p-1)
    w=b<<L
    j=int(np.frexp(b*((3*H-1)/(2*H))**2)[1])-1
    d=(H<<j)<<L
    rng=np.random.default_rng(seed)
    norm_tree=[];norm_terminal=[];mom=[];bad=0
    SNR=sqrt(n*(sqrt(2)-1)/2)
    for _ in range(reps):
        raw=[]
        for l in range(1<<L):
            a=rng.integers(H,2*H,size=(n,b),dtype=np.int64)
            c=rng.integers(H,2*H,size=(b,n),dtype=np.int64)
            raw.append(a@c)
        exact=sum(raw)
        S=[rn_store(t,p) for t in raw]
        for k in range(L+1):
            grid=(H<<j)<<k
            for z in S:
                bad+=int(np.sum((z%grid)!=0))+int(np.sum((z//grid<H)|(z//grid>=2*H)))
            if k<L:
                S=[rn_store(x+y,p) for x,y in zip(S[::2],S[1::2])]
        tree=(S[0]-exact).astype(float)/d
        terminal=(rn_store(exact,p)-exact).astype(float)/d
        v=np.linalg.svd(tree/SNR,compute_uv=False)
        mom.append([float(np.mean(v**(2*k))) for k in (1,2,3)])
        norm_tree.append(float(np.linalg.norm(tree,2)/sqrt(n)))
        norm_terminal.append(float(np.linalg.norm(terminal,2)/sqrt(n)))
    return dict(n=n,b=b,L=L,w=w,p=p,products=n*n*w*reps,
                entries=n*n*reps,anomalies=bad,mean_tree_top=float(np.mean(norm_tree)),
                mean_terminal_top=float(np.mean(norm_terminal)),normalized_singular_squared_moments=list(np.mean(mom,axis=0)))


if __name__=="__main__":
    report=dict(exact_maximum_recursion=highest(),
                finite_spectra=[spectra(24,128,5,16,6,42),spectra(48,128,6,17,5,491),spectra(64,128,6,17,4,511)])
    out=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("DENSE-BLOCK-SEEDED-PAIRWISE-RNE-SPECTRAL-LAW-REPLAY.json").write_text(out)
    print(report["finite_spectra"])
