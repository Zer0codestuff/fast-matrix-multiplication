#!/usr/bin/env python3
"""Exact 2D-essential tangent charts holding U or V literally fixed."""
from itertools import product
from pathlib import Path
from math import lcm
import numpy as np
from flint import nmod_mat
import hashlib,json
from verify_D873_DPS48_full_tangent import raw,mod
from verify_D858_fixed_output_dps_tangent import rec

def matrices(T,axis):
    order=[(axis+1)%3,(axis+2)%3,axis]
    U,V,W=[T[:,a]for a in order]
    J=np.zeros((48,32,16,16,16),dtype=np.int16)
    for k in range(48):
        for j in range(16):
            J[k,j,j,:,:]=np.outer(V[k],W[k]);J[k,16+j,:,j,:]=np.outer(U[k],W[k])
    J=J.reshape(1536,4096)
    UA=U.reshape(48,4,4);VA=V.reshape(48,4,4)
    G=[]
    for i,j in product(range(4),repeat=2):
        X=np.zeros((4,4),dtype=np.int64);X[i,j]=1
        G.append(np.column_stack(((UA@X).reshape(48,16),(-X@VA).reshape(48,16))).reshape(-1))
    for k in range(48):
        Z=np.zeros((48,32),dtype=np.int64);Z[k,:16]=U[k];Z[k,16:]=-V[k];G.append(Z.reshape(-1))
    return order,(U,V,W),J,np.stack(G)
def main():
    T,ds,_=raw();out=[]
    for axis in (0,1):
        order,(U,V,W),J,G=matrices(T,axis);p0=1009
        assert not np.count_nonzero(G@J.astype(np.int64))
        GR,r=mod(G%p0,p0).rref();assert r==63
        g0=[next(j for j in range(1536)if GR[i,j])for i in range(r)]
        free=[j for j in range(1536)if j not in set(g0)]
        C=J[free].T.astype(np.int64)
        xx=None;M=1;good={}
        for p in (65521,65519,65497,65479):
            N,n=mod(C%p,p).nullspace();assert n==2
            y=np.array([[int(N[i,j])for i in range(len(free))]for j in range(2)],dtype=np.int64)
            if xx is None:xx=y
            else:
                j=pow(M,-1,p)
                xx=xx+M*((y-xx)*j%p)
            M*=p
            for i in range(2):
                if i in good:continue
                q=[rec(int(v),M)for v in xx[i]]
                if None in q:continue
                d=lcm(*(x.denominator for x in q))
                v=np.array([int(x*d)for x in q],dtype=np.int64)
                if np.any(C@v):continue
                z=np.zeros(1536,dtype=np.int64);z[free]=v
                good[i]=[[int(j),int(v)]for j,v in enumerate(z)if v]
            print('UVW'[axis],p,len(good),flush=True)
            if len(good)==2:break
        assert len(good)==2
        out.append(dict(fixed_axis='UVW'[axis],working_order=order,gauge_coords=g0,tangent_dim_modulo_gauge=2,
                        exact_sparse_tangent_basis=[good[0],good[1]],restricted_Jacobian_rank=1471))
    d=json.dumps(out,indent=2)+'\n';Path('verify-D878-DPS48-other-fixed-leg-tangents.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
