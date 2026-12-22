#!/usr/bin/env python3
"""Finite diagnostics: exact stored products, tie-even integer grids, no timing."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import numpy as np


def residual(x,D):
    q,r=divmod(x,D)
    return (q+int(2*r>D or (2*r==D and q&1)))*D-x


def small_exhaustive():
    n,w,H=2,2,4
    p=H.bit_length()
    mean=w*(3*H-1)**2//4
    D=1<<(mean.bit_length()-p)
    tot=0
    trace=0
    for v in product(range(H,2*H),repeat=2*n*w):
        a,b=v[:n*w],v[n*w:]
        r=[residual(sum(a[i*w+k]*b[k*n+j] for k in range(w)),D)
           for i in range(n) for j in range(n)]
        trace+=(r[0]**2+r[1]**2)**2+(r[2]**2+r[3]**2)**2+2*(r[0]*r[2]+r[1]*r[3])**2
        tot+=1
    s2=Fraction(D*D+2,12*D*D)
    q4=sum(Fraction(residual(x,D),D)**4 for x in range(2*D))/(2*D)
    iid=4*q4+8*s2*s2
    exact=Fraction(trace,tot*D**4)
    assert exact>0 and iid>0
    return dict(n=n,width=w,H=H,exhaustive_input_tuples=tot,
                exact_fourth_trace=str(exact),iid_reference_fourth_trace=str(iid))


def rndiff(W,d):
    q=W//d
    r=W%d
    bump=(2*r>d)|((2*r==d)&((q%2)==1))
    return (q+bump)*d-W


def matrix_diag(n,p,reps):
    w=n
    H=1<<(p-1)
    rng=np.random.default_rng(945136+n+p)
    mu=(w*(3*H-1)**2)//4
    j=mu.bit_length()-1-2*(p-1)
    D=H<<j
    sigma=float(Fraction(D*D+2,12*D*D))**0.5
    er=0
    edges=[]
    sample_mom=[]
    lower=[0,0,0]
    for _ in range(reps):
        A=rng.integers(H,2*H,size=(n,w),dtype=np.int64)
        B=rng.integers(H,2*H,size=(w,n),dtype=np.int64)
        W=A@B
        assert np.max(W)<2**53
        j_actual=np.frexp(W.astype(np.float64))[1]-p
        d=np.left_shift(np.ones_like(W),np.maximum(0,j_actual))
        fixed=rndiff(W,D)
        actual=rndiff(W,d)
        er+=np.count_nonzero(actual!=fixed)
        x=actual.astype(np.float64)/(D*sigma*np.sqrt(n))
        s=np.linalg.svd(x,compute_uv=False)
        edges.append(float(s[0]))
        sample_mom.append([float(np.mean(s**(2*k))) for k in (1,2,3)])
    return dict(n=n,width=w,precision=p,repeats=reps,number_checked=n*n*reps,
                actual_vs_fixed_disagreements=int(er),top_edge_min=min(edges),
                top_edge_mean=float(np.mean(edges)),top_edge_max=max(edges),
                singular_squared_moments=list(np.mean(sample_mom,axis=0)))


if __name__=="__main__":
    report=dict(exact_small=small_exhaustive(),
                diagnostics=[matrix_diag(n,11,8) for n in (16,32,64,128)])
    result=json.dumps(report,indent=2,sort_keys=True)+"\n"
    Path("DENSE-FINAL-RNE-ERROR-QUARTER-CIRCLE-LAW-REPLAY.json").write_text(result)
    print(result,end="")
