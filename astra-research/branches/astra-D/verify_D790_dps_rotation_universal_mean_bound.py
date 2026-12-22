#!/usr/bin/env python3
"""All rotations of five prior formulas: exact lower on mean even with arbitrary switching."""
from pathlib import Path
src=Path('verify_D788_DPS_followup_output_comparators.py').read_text().split('rs=[]')[0]
exec(src)
import numpy as np
from math import floor

S=10**6
N=65536
i=np.arange(N+1,dtype=np.int64)
cc=(S*(N*N-i*i))//(N*N+i*i)
ss=(S*(2*i*N))//(N*N+i*i)
ms=(-S*(2*i*N))//(N*N+i*i)
Q=np.stack((np.stack((cc,ms),axis=1),np.stack((ss,cc),axis=1)),axis=1)
assert int(np.abs(Q).max())<=S
def floor_mat_after_div(M, d2):
    if d2==1:l0=h0=F(1)
    else:
        lo,hi=qi(d2);l0=sqrtbr(lo)[0];h0=sqrtbr(hi)[1]
    assert l0>0
    ll=[]
    for row in M:
        qrow=[]
        for x in row:
            lo,hi=qi(x)
            cases=[a/b for a in [lo,hi] for b in [l0,h0]]
            q=round(((min(cases)+max(cases))/2)*S)
            assert max(abs(x-F(q,S)) for x in cases)<F(1,S)
            qrow.append(q)
        ll.append(qrow)
    return np.array(ll,dtype=np.int64)
def comp(M):
    return sum(x*x for x in entries(M))
rec=[]
for n in [98,101,102,103,104]:
    m=matlist(n)
    out={}
    for k in range(3):
        others=[j for j in range(3) if j!=k]
        mats=[[list(v[:2]),list(v[2:])] for v in m[k]]
        w=[]
        w_hi=[]
        for i in range(7):
            a,b=(sum(x*x for x in m[z][i]) for z in others)
            uj,ul=qi(a*b)
            w.append(floor(sqrtbr(uj)[0]*S)); w_hi.append(sqrtbr(ul)[1])
        assert all(q>0 and q<3*S for q in w)
        assert all(qi(comp(t))[1]<9 for t in mats)
        assert sum(a*sqrtbr(qi(comp(t))[1])[1] for a,t in zip(w_hi,mats))<13
        sids=[j for j in range(7) if Det(mats[j])!=0]
        assert len(sids)==1
        special=mats[sids[0]]
        H=mm(T(special),special)
        assert H[0][0]==H[1][1] and H[0][1]==0 and H[1][0]==0
        d2=H[0][0]
        # For left frame aligning a nonzero column of the special matrix, its
        # transform is U C0^T/s, right frame U, modulo harmless signed row permutations.
        possibilities=[(T(special),d2,True)]
        # For each rank-one C, all its nonzero columns share the same fixed ray.
        for j,t in enumerate(mats):
            if j in sids:continue
            u,v=next((x,y) for x,y in T(t) if x!=0 or y!=0)
            possibilities.append(([[u,v],[-v,u]],u*u+v*v,False))
        mini=[]
        for L,d2,left_follows_Q in possibilities:
            h=np.zeros((N+1,),dtype=np.int64)
            for tt,v in zip(mats,w):
                M=floor_mat_after_div(mm(L,tt),d2)
                assert int(np.abs(M).max())<3*S+1
                X=(Q@M)//S if left_follows_Q else M
                Y=(X@Q.transpose(0,2,1))//S
                # Uniform absolute entry error <20/S after one or two multiplies, see note.
                h+=v*np.sum(np.maximum(np.abs(Y)-20,0),axis=(1,2))
            assert bool(np.all(h>180094*(S*S//10000))),(n,k,left_follows_Q,float(h.min())/(4*S*S))
            mini.append(int(h.min()))
        out[k]=dict(grid_curves=len(possibilities),grid_checks=len(possibilities)*(N+1),
                    minimum_approx_grid_lower=min(mini)/(4*S*S))
    rec.append(dict(equation=n,results=out))
bound=F(450235,100000)-F(26,N)
assert bound>F('4.50195')
dct=dict(source_sha=sha,exact_integer_curve_grid_checks=sum(v['grid_checks'] for t in rec for v in t['results'].values()),
         rounded_fixed_point_scale=S,tan_half_grid=N,claimed_strict_lower=str(bound),
         approximately=float(bound),comparators=rec)
Path('verify-D790-dps-rotation-universal-mean-bound.json').write_text(json.dumps(dct,indent=2)+'\n')
print(json.dumps(dct))
