#!/usr/bin/env python3
"""Exact W subspace occupation bounds for alternatives outside D868 wide span."""
from itertools import combinations
from pathlib import Path
import numpy as np
from flint import nmod_mat,fmpz_mat
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def main():
    K=json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['moving_labels']
    (_, _),(_, _),(W,dw)=map(ints,zip(*load()))
    p=1009;Z0=W[K]
    qs=piv(Z0.tolist(),p);assert len(qs)==12 and fmpz_mat(*Z0.shape,Z0.flatten().tolist()).rank()==12
    Z=Z0[:,qs]%p
    # Reduction injects mod p on the 12-dimensional span; C-rank drops
    # cannot give higher mod p rank, so the mod p max is a valid upper over C.
    out=[]
    for d in range(1,7):
        states=set();bc=0;best=[];enumerated=0
        for I in combinations(range(24),d):
            enumerated+=1
            X,r=nmod_mat(d,12,Z[list(I)].flatten().tolist(),p).rref()
            if r!=d:continue
            R=tuple(map(int,X.entries()))
            if R in states:continue
            states.add(R);R=np.array(R,dtype=np.int64).reshape(d,12)
            ix=[int(np.flatnonzero(z)[0])for z in R]
            M=(Z-Z[:,ix]@R)%p
            B=np.flatnonzero(~np.any(M,axis=1)).tolist()
            if len(B)>bc:bc=len(B);best=B
        exact=int(fmpz_mat(*Z0[best].shape,Z0[best].flatten().tolist()).rank())
        o=dict(d=d,upper_occupancy=bc,maximizer_indices_in_packet=best,
               rank_over_Q_of_example=exact,trials=enumerated,distinct_mod_spans=len(states))
        out.append(o); print(o,flush=True)
    stats=dict(packet_labels=K,prime=p,pivot_coordinates=qs,profiles=out)
    s=json.dumps(stats,indent=2)+'\n';Path('verify-D871-DPS48-wide-space-exterior-occupancy.json').write_text(s)
    print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
