#!/usr/bin/env python3
"""Replay the three exact unimodular rebases, then every ordered Brent coefficient."""
from row_primitive import *
from gauge_complete import inverse
import gzip

def check_balanced(F):
    # Independently enumerate coefficients rather than compare a sampled ring fixture.
    n=F.shape[1];m=len(F)
    assert F.shape==(336,3,8,8)
    R=np.zeros((64,64,64),dtype=np.int32)
    for X,Y,Z in F:
        a=np.flatnonzero(X);b=np.flatnonzero(Y);c=np.flatnonzero(Z)
        u=X.ravel()[a].astype(np.int32);v=Y.ravel()[b].astype(np.int32);w=Z.ravel()[c].astype(np.int32)
        R[np.ix_(a,b,c)] += u[:,None,None]*v[None,:,None]*w[None,None,:]
    for i,j,k in itertools.product(range(8),repeat=3):
        R[8*i+j,8*j+k,8*i+k]-=1
    assert not np.count_nonzero(R)
    return dict(ordered_coefficients=64**3,brent_nonzero_residual=0,no_wrap_bound=337,product_nodes=m)

def main(path):
    s=path.read_text().split('result ')
    assert len(s)==2
    lines=s[-1].strip().splitlines();a,b=map(int,lines[0].split())
    assert len(lines)==25 and (a,b)==(0,1)
    G=np.array([[int(t)for t in L.split()]for L in lines[1:]],dtype=np.int64).reshape(3,8,8)
    I=[]
    for A in G:
        J=inverse(A)
        assert all(z.denominator==1 for u in J for z in u) # exact unimodularity
        I.append(np.array([list(map(int,u))for u in J],dtype=np.int64))
    I=np.array(I);Z=np.eye(8,dtype=np.int64)
    assert np.array_equal(G@I,np.broadcast_to(Z,G.shape))and np.array_equal(I@G,np.broadcast_to(Z,G.shape))
    max_input=max(int(abs(F).max())for F in CY)
    assert 8*8*int(abs(G).max())*int(abs(I).max())*max_input<2**60
    F0=[G[i]@F@I[(i+1)%3]for i,F in enumerate(CY)]
    assert int(max(abs(F).max()for F in F0))==1
    F2=[F0[0],F0[1],F0[2].transpose(0,2,1)]
    F=np.array(F2,dtype=np.int8).transpose(1,0,2,3)
    assert np.all(np.any(F,axis=(2,3)))
    O=check_balanced(F)
    U=F.reshape(336,3,64);o=dict(shape=[8,8,8],rank=336,coefficient_set=[-1,0,1],
        nonzero_by_leg=np.count_nonzero(U,axis=(0,2)).tolist(),max_abs_coefficient=1,exact=O,
        ordering='A,B,C respectively row-major, ordinary C=AB, ordered multiplication',
        source=D_SOURCE if False else S.name,source_sha=P,pure_physical_unimodular_isotopy=True,
        matrices=G.tolist(),inverses=I.tolist(),term_factors=U.tolist())
    name=H/'8x8x8-r336-ZT-rebased.json.gz'
    name.write_bytes(gzip.compress((json.dumps(o,separators=(',',':'))+'\n').encode(),mtime=0))
    out=dict(artifact=name.name,sha=hashlib.sha256(name.read_bytes()).hexdigest(),
             nonzero_by_leg=o['nonzero_by_leg'],exact=O,source_sha=P)
    p=H/'ternary-replay.json';p.write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':
    main(H/'physical-scout.log')
