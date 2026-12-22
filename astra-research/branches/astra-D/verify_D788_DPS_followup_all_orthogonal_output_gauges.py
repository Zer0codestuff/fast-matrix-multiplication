#!/usr/bin/env python3
"""Matched older physical formulas, now with arbitrary real output-space rotations."""
from pathlib import Path
src=Path('verify_D788_DPS_followup_output_comparators.py').read_text().split('rs=[]')[0]
exec(src)
import numpy as np
from math import ceil

S=1000
N=512
i=np.arange(N+1,dtype=np.int64)
D1=N*N+i*i
D=D1[:,None]*D1[None,:]
assert int(D.max())==2**38
R=np.stack((np.stack((N*N-i*i,-2*N*i),axis=1),np.stack((2*N*i,N*N-i*i),axis=1)),axis=1)
assert int(np.abs(R).max())<=2**19
items=[]
for n in [98,101,102,103,104]:
    mats=matlist(n)
    matches=tenok(mats)
    assert len(matches)==1
    modes=[]
    for mode in range(3):
        h=[(mode+1)%3,(mode+2)%3]
        other=[sum(x*x for x in mats[h[0]][i])*sum(x*x for x in mats[h[1]][i]) for i in range(7)]
        cw=[sqrtbr(qi(x)[1])[1] for x in other]
        ww=[int(S*sqrtbr(qi(x)[0])[0]) for x in other]
        assert all(w>0 for w in ww)
        AA=[np.array([int((S*qi(x)[0]).__floor__()) for x in ts],dtype=np.int64).reshape(2,2) for ts in mats[mode]]
        # Approximate each raw coefficient by signed integer/S. Verify error individually, not a heuristic.
        for idx in range(7):
            assert all(max(abs(F(int(z),S)-a),abs(F(int(z),S)-b))<F(1,S)
                       for z,x in zip(AA[idx].flat,mats[mode][idx]) for a,b in [qi(x)])
        assert all(int(np.abs(A).max())<2000 for A in AA)
        # Exact safe int64 bound for all weighted sums, before their max over coordinates.
        # Each normalized R row is a unit vector. The certified triangle/Frobenius
        # bound is <13 for all expressions, including integer approximation.
        approx_abs=sum(F(w,S)*sqrtbr(F(sum(int(z)**2 for z in A.flat),S*S))[1] for A,w in zip(AA,ww))
        actual_frob=sum(w*sqrtbr(qi(sum(x*x for x in M))[1])[1] for M,w in zip(mats[mode],cw))
        assert approx_abs<13 and actual_frob<13
        assert 13*(2**38)*S*S<2**63 and 8*2000*(2**19)**2<2**63
        mx=np.zeros_like(D)
        for a,b in product(range(2),repeat=2):
            weight=np.zeros_like(D)
            for M,w in zip(AA,ww):
                lef=R[:,a,:] @ M
                sc=lef @ R[:,b,:].T
                # Four errors <1/S, rotated by scalars of absolute value <=1.
                weight+=w*np.maximum(np.abs(sc)-4*D,0)
            mx=np.maximum(mx,weight)
        # Threshold uses exactly divisible S²/100 to avoid integer overflow.
        assert bool(np.all(mx>521*(S*S//100)*D)),(n,mode,float(np.min(mx/(S*S*D))))
        mb=int(np.argmin(mx/(S*S*D)))
        modes.append(dict(output_mode=mode,approximately_minimum_grid_lower=float((mx/(S*S*D)).flat[mb]),
                          checked=mx.size, proved_grid_lower='521/100'))
    items.append(dict(equation=n, modes=modes,original_tensor_orientation=matches[0]))
# Lipschitz <=13 in each real rotation angle by the strict Frobenius bound;
# each t in [0,1] parametrizes it with derivative <=2, each move <=1/(2N).
cover=F(521,100)-F(26,N)
assert cover>F('5.159')
summary=dict(whole_continuous_real_orthogonal_orbit_floor=str(cover),approx=float(cover),
             pair_grid_size=(N+1)**2, exact_grid_checks=len(items)*3*(N+1)**2, source_sha=sha,
             scope='These five older formula shapes, output choice and arbitrary rotations; does not bound arbitrary nonorthogonal changes to them.',
             source_equations=items)
Path('verify-D788-DPS-followup-all-orthogonal-output-gauges.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps([(a['equation'],[m['approximately_minimum_grid_lower'] for m in a['modes']]) for a in items]))
print('strict global portfolio floor',cover)
