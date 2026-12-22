#!/usr/bin/env python3
"""Actual unseeded scalar RNE and exact rational anchor transport."""
from collections import Counter
import json
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store, rn_grid


def grid(a, den, H):
    # Guess binary exponent, then certify it with exact integer comparisons.
    a = np.asarray(a)
    k = np.frexp(a.astype(np.float64)/den)[1].astype(np.int64)-1
    assert np.min(k) >= 0
    base = np.left_shift(np.ones_like(a), k)
    assert np.all(a >= base*den) and np.all(a < 2*base*den)
    return (base*den)//H, k


def update(a, den, H):
    D, ki = grid(a,den,H)
    z = rn_grid(a,D)
    _, ko = grid(z,den,H)
    return z, (ki,ko)


def anchor_tests():
    rng = np.random.default_rng(41325)
    cases = translations = blocks = antipairs = mutants = irregular = 0
    worst_tv = 0.0
    for p,b in ((6,4),(7,8),(8,8),(8,16)):
        H = 1 << (p-1)
        for rep in range(8):
            A = rng.integers(H,2*H,b,dtype=np.int64)
            B = rng.integers(H,2*H,b,dtype=np.int64)
            x = int(A[0])
            den = H*H*x
            t = np.arange(x*H,2*x*H,dtype=np.int64)
            allprod = np.tile((A*B*x)[:,None],(1,len(t)))
            allprod[0] = x*t
            T, trace = update(allprod,den,H)
            tprofile = [trace[0][0],trace[1][0]]
            while len(T) > 1:
                if len(T) == 2:
                    children = T.copy()
                P = T[::2]+T[1::2]
                T, trace = update(P,den,H)
                tprofile.extend([trace[0][0],trace[1][0]])
            root = T[0]
            direct = root-P[0]
            Dc, kc = grid(children,den,H)
            Dp, kp = grid(P[0],den,H)
            assert np.all(root[1:]>=root[:-1])
            fcnt = Counter(root.tolist())
            scnt = Counter(root[::x].tolist())
            # Exact TV numerator over 2*x*H.
            tv_num = sum(abs(fcnt[u]-x*scnt[u]) for u in fcnt)
            assert tv_num <= 2*(x+1)*len(fcnt)
            worst_tv = max(worst_tv,tv_num/(2*x*H))
            profile = np.array(tprofile)
            cuts = [0,*[int(i) for i in np.flatnonzero(np.any(np.diff(profile,axis=1)!=0,axis=0))+1],len(root)]
            irregular += (len(cuts)>2)
            for a,c in zip(cuts,cuts[1:]):
                j = int(profile[-1,a])
                bstep = H << (j+1)
                rshift = (den//H) << (j+1)
                if c-a > bstep:
                    assert np.all(root[a+bstep:c]-root[a:c-bstep] == rshift)
                    translations += c-a-bstep
                if c-a > bstep//2:
                    # Negative control: odd root shifts may break translation at ties.
                    mutants += int(np.sum(root[a+bstep//2:c]-root[a:c-bstep//2] != rshift//2))
                S = 4
                period = S*bstep//2
                if c-a >= period:
                    res = (root[a:a+period]//(rshift//2))%S
                    for k in range(S):
                        assert np.sum(res==k) == np.sum(res==(k+2)%S)
                    blocks += 1
                if kc[0,a]==kc[1,a]==kp[a]-1:
                    ap = H << int(kp[a])
                    if c-a > ap:
                        assert np.all(direct[a+ap:c] == -direct[a:c-ap])
                        antipairs += c-a-ap
            cases += 1
    assert translations and antipairs and irregular and mutants and blocks
    return dict(cases=cases,even_transport_checks=translations,periodic_high_digit_tables=blocks,
                direct_antiperiod_checks=antipairs,odd_shift_mutant_failures=mutants,
                changing_binade_profiles=irregular,worst_lattice_vs_fine_tv=worst_tv)


def replay(p,w,trials):
    H = 1<<(p-1)
    rng = np.random.default_rng(748275+w+p)
    totals = [Counter() for _ in range(w.bit_length())]
    Xs = []
    for start in range(0,trials,8):
        batch = min(8,trials-start)
        A = rng.integers(H,2*H,size=(batch,w),dtype=np.int64)
        B = rng.integers(H,2*H,size=(batch,w),dtype=np.int64)
        W = A*B
        truth = W.sum(axis=1)
        S = rn_store(W,p)
        m = 1
        for row in totals:
            D = 2*H*m
            row['odd']+=int(np.sum((S//D)%2))
            row['count']+=S.size
            row['grid_deviations']+=int(np.sum((S//D<H)|(S//D>=2*H)))
            if S.shape[1]>1:
                P = S[:,::2]+S[:,1::2]
                both_bin = ((H<=S//D)&(S//D<2*H))
                good = both_bin[:,::2] & both_bin[:,1::2]
                row['ties_good'] += int(np.sum((P%(2*D)==D)&good))
                row['adds_good'] += int(np.sum(good))
                S=rn_store(P,p)
                m*=2
        Xs.extend(((S[:,0]-truth)/(2*H*w)).tolist())
    zs=np.array(Xs)
    mu=float(np.mean(zs))
    zn=zs-mu
    V=float(np.mean(zn*zn))
    return dict(p=p,w=w,trials=trials,stored_products=w*trials,mean=mu,
                variance=V,kurtosis=float(np.mean(zn**4)/V**2),
                odd_by_level=[c['odd']/c['count'] for c in totals],grid_deviations=[c['grid_deviations'] for c in totals],
                tie_rate_on_predicted_child_grids=[c['ties_good']/c['adds_good'] for c in totals[:-1]])


if __name__ == '__main__':
    report=dict(anchor_proof_replay=anchor_tests(),
                actual=[replay(13,1024,1024),replay(16,8192,768),replay(18,16384,1024)])
    out=json.dumps(report,indent=2,sort_keys=True)+'\n'
    Path('PURE-PAIRWISE-RNE-ACTUAL-STORED-PARITY-LAW-REPLAY.json').write_text(out)
    print(out,end='')
