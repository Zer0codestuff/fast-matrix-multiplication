#!/usr/bin/env python3
"""Check if tensor equations transverse to residual Tucker support cut out all marked conditions."""
from pathlib import Path
from itertools import product
import numpy as np,json
from verify_D873_DPS48_full_tangent import raw,mod
from scout_D1018_DPS48_core_stabilizer import piv,inv,get

def main():
 p=1009;T,ds,J=raw();T=T.astype(np.int64)
 coords,frames=get(p);outs=[];Ps=[]
 for E in frames:
    I=piv(E.T,p);V=[i for i in range(16)if i not in I]
    W=np.column_stack((E,np.eye(16,dtype=np.int64)[:,V]))
    Ps.append(inv(W,p))
 # Three small BLAS-style int64 mode products, each separately reduced.
 X=J.astype(np.int64).reshape(-1,16,16,16)%p
 X=np.einsum('ai,pijk->pajk',Ps[0],X)%p
 X=np.einsum('bj,pajk->pabk',Ps[1],X)%p
 X=np.einsum('ck,pabk->pabc',Ps[2],X)%p
 inside=np.array([max(i)<8 for i in product(range(16),repeat=3)])
 Y=X.reshape(2304,4096)[:,~inside]
 A,r=mod(Y.T,p).rref()
 print('unrestricted normal rank',r,'need',1805,flush=True)
 g=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_text())
 B=json.loads(Path('verify-D875-DPS48-full-exact-second-order.json').read_text())
 free=set(g['gauge_pivot_coordinates']);extras=set(B['chart_free_tensor_coordinates'])
 ii=np.array([next(j for j in range(2304)if A[k,j])for k in range(r)])
 ir=piv(Y[ii,:],p)
 assert mod(Y[ii][:,ir],p).rank()==r
 # Also measure the rank if independent exterior summand weights are allowed.
 stats=dict(normal_rank=r,needed_rank=1805,expected_marked_dimension=499,normal_pivot_variables=ii.tolist(),normal_pivot_rows=np.flatnonzero(~inside)[ir].tolist(),
            chosen_frames=[e.tolist()for e in frames],prime=p)
 Path('scout-D1021-DPS48-exterior-marked-normal-system.json').write_text(json.dumps(stats,indent=2)+'\n')
if __name__=='__main__':main()
