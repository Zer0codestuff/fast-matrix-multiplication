#!/usr/bin/env python3
"""Literal staircase transport, mixed-grid references, and lower-p physical tests."""
from collections import Counter
import json
from pathlib import Path
from random import Random
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store
from verify_pure_pairwise_rne_supercrossover_parity_law import round_grid_int


def pattern_checks():
    rng=Random(81)
    M=256
    S=8
    modes=Counter()
    n_arc=n_shift=n_pair=bad_phase=bad_unshifted=0
    data=[]
    for run in range(10):
        side=[]
        for arm in [0,1]:
            cuts=[rng.randrange(-5,6),rng.randrange(-5,6),rng.randrange(-5,6)]
            a=[rng.randrange(10,100) for _ in cuts]
            rows={}
            shift=2+run%3
            for z in range(-10,11):
                g=16*(1+int(z+shift>=0))
                gs=[2*(1+(z>=cuts[0])),4*(1+(z>=cuts[1])),8*(1+(z>=cuts[2])),g]
                def f(y):
                    for x,grid in zip([*a,0],gs):
                        y=round_grid_int(y+x,grid)
                    return y//g
                seq=[f(y) for y in range(M)]
                assert seq==sorted(seq)
                for r,b in enumerate(seq):
                    assert f(r+2*g)==b+2
                    assert f(r+M)==b+M//g
                    n_shift+=2
                P=Counter(q%S for q in seq)
                for k in range(S):
                    assert P[k]==P[(k+2)%S]
                    assert sum(q%S==k and (i==0 or seq[i-1]%S!=k)
                               for i,q in enumerate(seq)) <= 4
                    n_arc+=1
                rows[z]=(g,P,f((73*z+17+11*arm)%M)%S)
            side.append(rows)
        old_bad=0
        for z1,(g1,P1,mut1) in side[0].items():
            for z2,(g2,P2,mut2) in side[1].items():
                G=32*(1+int(z1+z2+2*shift>=0))
                Gbad=32*(1+int(z1+z2>=0))
                assert max(g1,g2)<=G and min(g1,g2)<G
                old_bad+=int(g1==g2==32 and Gbad==32)
                mode=(G,tuple(sorted([g1,g2])))
                modes[str(mode)]+=1
                es=0
                for X,x in P1.items():
                    for Y,y in P2.items():
                        k=X*g1+Y*g2
                        es+=x*y*(round_grid_int(k,G)-k)
                        n_pair+=1
                assert es==0
                m=mut1*g1+mut2*g2
                bad_phase+=round_grid_int(m,G)!=m
        assert old_bad>0
        bad_unshifted+=old_bad
        data.append(dict(shift=shift,cuts_left=list(side[0])[:2],unshifted_illegal_equal_grids=old_bad))
    assert len(modes)==4 and min(bad_phase,bad_unshifted)>0
    return dict(shift_checks=n_shift,residue_arcs=n_arc,ordered_residue_pairs=n_pair,geometries=dict(modes),
                unshifted_geometry_failures=bad_unshifted,deterministic_correlated_phase_nonzero_samples=bad_phase)


def physical(p,w,trials,seed):
    H=1<<(p-1)
    rng=np.random.default_rng(seed)
    x,y=3*H//2,(6*H+2)//5
    mean_x=(H+x-1)/(2*H);mean_y=(y+2*H-1)/(2*H)
    v=lambda a,b:((b-a)**2-1)/(12*H*H)
    sig=np.sqrt(v(H,x)*v(y,2*H)+mean_x**2*v(y,2*H)+mean_y**2*v(H,x))
    err=[]; Macro=[]
    for i in range(0,trials,16):
        n=min(16,trials-i)
        U=rng.integers(H,x,(n,w),dtype=np.int64)*rng.integers(y,2*H,(n,w),dtype=np.int64)
        T=U.sum(axis=1)
        V=rn_store(U,p)
        while V.shape[1]>1:V=rn_store(V[:,::2]+V[:,1::2],p)
        err.extend(((V[:,0]-T)/(2*w*H)).tolist())
        Macro.extend((T>=2*w*H*H).tolist())
    E=np.array(err);C=np.array(Macro)
    return dict(w=w,p=p,products=w*trials,trials=trials,H_over_sqrtw=H/np.sqrt(w), H_over_w=H/w,
          tau=(mean_x*mean_y-2)*np.sqrt(w)/sig,mean=float(E.mean()),var=float(E.var(ddof=1)),
          cond_var_lo=float(E[~C].var()),cond_var_hi=float(E[C].var()),upper=float(C.mean()))


if __name__=='__main__':
    data=dict(tables=pattern_checks(),physical=[physical(p,w,n,s) for p,w,n,s in [
        (9,8192,512,804), (11,32768,384,908), (13,65536,256,1541)]])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(data,indent=2))
