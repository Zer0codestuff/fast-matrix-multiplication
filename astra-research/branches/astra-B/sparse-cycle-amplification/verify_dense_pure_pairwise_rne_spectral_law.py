#!/usr/bin/env python3
"""Literal quantized frozen-tape replay and pure-pairwise spectral diagnostics."""
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store, rn_grid


def raw_grid(a,p):
    return np.left_shift(np.ones_like(a),np.maximum(0,np.frexp(a.astype(np.float64))[1]-p))


def stack(a):
    return a[...,::2]+a[...,1::2]


def frozen(n,w,p,b,mesh_pow,rng):
    H=1<<(p-1)
    U=H>>mesh_pow
    A=rng.integers(H,2*H,(n,1,w),dtype=np.int64)
    B=rng.integers(H,2*H,(1,n,w),dtype=np.int64)
    W=A*B
    cell=max(2,H//1024)
    corner=(A//cell*cell)*(B//cell*cell)
    Q=np.where(W%U==0,W,(W//U)*U+U//2)
    truth=W.sum(axis=-1)
    quant=Q.sum(axis=-1)
    P=W
    grid=raw_grid(corner,p)
    actual=rn_store(P,p)
    surrogate=rn_grid(Q,grid)
    matches=np.ones((n,n),dtype=bool)
    checks=bad=0
    exact_ties=int(np.sum(P % raw_grid(P,p)*2 == raw_grid(P,p)))
    singleton_ties=int(np.sum((W%U==0) & (P % raw_grid(P,p)*2 == raw_grid(P,p))))
    assert exact_ties==singleton_ties
    for m in (1<<k for k in range(w.bit_length())):
        bad_here=grid!=raw_grid(P,p)
        bad+=int(np.sum(bad_here))
        matches &= ~np.any(bad_here,axis=-1)
        assert np.all(actual[matches]==surrogate[matches])
        checks+=int(np.sum(matches))*P.shape[-1]
        if m < w:
            P=stack(actual)
            Ps=stack(surrogate)
            corner=stack(corner)
            grid=raw_grid(corner,p) if 2*m<b else np.full_like(corner,4*H*m)
            actual=rn_store(P,p)
            surrogate=rn_grid(Ps,grid)
    e=actual[...,0]-truth
    f=surrogate[...,0]-quant
    assert np.max(np.abs(e[matches]-f[matches]),initial=0)<=w*U//2
    return dict(p=p,n=n,w=w,representations=int(W.size),matched_intermediates=checks,
                matched_outputs=int(np.sum(matches)),bad_bin_choices=bad,
                exact_leaf_ties_preserved=singleton_ties)


def exact_phase_reference():
    w=8; b=4; mesh_den=8; M=16*w*mesh_den
    # Fixed irregular binade grid schedule for a four-leaf block.
    G0=np.array([1,2,2,1])[:,None]*mesh_den
    G1=np.array([4,2])[:,None]*mesh_den
    G2=2*b*mesh_den
    rng=np.random.default_rng(763713)
    q=np.arange(1,M,2,dtype=np.int64)
    count=reflections=shifts=mutant=0
    for i in range(12):
        W=np.tile(2*rng.integers(0,M//2,(4,1),dtype=np.int64)+1,(1,len(q)))
        W[i%4]=q
        def tape(X):
            S=rn_grid(X,G0)
            S=rn_grid(S[::2]+S[1::2],G1)
            return rn_grid((S[::2]+S[1::2])[0],G2)
        U=tape(W)
        R=tape((-W)%M)
        e=U-W.sum(axis=0)
        f=R-((-W)%M).sum(axis=0)
        assert np.all(e==-f)
        reflections+=len(q)
        A=W.copy()
        A[i%4]=(A[i%4]+2*G2)%M
        T=tape(A)
        assert np.all((T-U-2*G2)%M==0)
        shifts+=len(q)
        K=U//G2 % (M//G2)
        h=np.bincount(K,minlength=M//G2)
        assert np.all(h==np.roll(h,2))
        A[i%4]=(W[i%4]+G2)%M
        mutant+=int(np.sum((tape(A)-U-G2)%M!=0))
        count+=len(h)
    assert mutant>0
    return dict(reflection_checks=reflections,even_transport_checks=shifts,
                conditional_parity_counters=count,odd_transport_incorrect=mutant)


def diagnostics(n,w,p,trials,rng):
    H=1<<(p-1)
    sv=[]; sterm=[]; variances=[]; moments=np.zeros(3); mt=0
    for _ in range(trials):
        A=rng.integers(H,2*H,(n,1,w),dtype=np.int64)
        B=rng.integers(H,2*H,(1,n,w),dtype=np.int64)
        W=A*B
        truth=W.sum(axis=-1)
        S=rn_store(W,p)
        while S.shape[-1]>1:
            S=rn_store(stack(S),p)
        den=2*H*w
        E=(S[...,0]-truth)/den
        Et=(rn_store(truth,p)-truth)/den
        a=np.linalg.svd(E,compute_uv=False)/np.sqrt(n)
        d=np.linalg.svd(Et,compute_uv=False)/np.sqrt(n)
        sv.append(float(a[0]))
        sterm.append(float(d[0]))
        variances.append(float(np.mean(E*E)))
        mt+=float(np.mean(E))
        V=(np.sqrt(2)-1)/2
        moments += [np.mean((a*a/V)**k) for k in (1,2,3)]
    return dict(n=n,w=w,p=p,trials=trials,stored_products=n*n*w*trials,
                normalized_spectrum_top_mean=float(np.mean(sv)),terminal_top_mean=float(np.mean(sterm)),
                tree_error_mse=float(np.mean(variances)),tree_error_mean=mt/trials,
                normalized_spectrum_squared_moments=(moments/trials).tolist())


if __name__=='__main__':
    rng=np.random.default_rng(682413)
    report=dict(phase_tape=exact_phase_reference(),
                frozen=[frozen(7,32,p,8,2,rng) for p in (9,12,16,19)],
                diagnostics=[diagnostics(n,w,p,6,rng) for (n,w,p) in ((16,128,14),(32,256,17),(64,1024,19))])
    s=json.dumps(report,indent=2,sort_keys=True)+'\n'
    Path('DENSE-PURE-PAIRWISE-RNE-SPECTRAL-LAW-REPLAY.json').write_text(s)
    print(s,end='')
