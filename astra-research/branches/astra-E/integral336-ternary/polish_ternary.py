#!/usr/bin/env python3
"""Optimize each inner 7-product gauge on the frozen globally ternary physical chart."""
from row_primitive import *
from itertools import product
import gzip

T=H.parents[1]/'astra-D'/'verify-D1046-DPS48-all-ring-336-Eisenstein-block-tape.json'
W=H/'8x8x8-r336-ZT-rebased.json.gz'
U=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.int64).reshape(7,2,2)
V0=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.int64).reshape(7,2,2)
C=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.int64).reshape(7,2,2).transpose(0,2,1)

def main():
    F=json.loads(gzip.decompress(W.read_bytes()))
    G=np.array(F['matrices'],dtype=np.int64);J=np.array(F['inverses'],dtype=np.int64)
    R=np.array([z['integer_primitive_outer_maps']for z in json.loads(T.read_text())['all_primitive_outer_map_contents']],np.int64)
    # Position vector order from the already verified D1047 materializer.
    ix=np.array([8*(2*i+r)+2*j+s for i,j,r,s in product(range(4),range(4),range(2),range(2))])
    Q=np.array(F['term_factors'],dtype=np.int64).reshape(48,7,3,64)
    info=json.loads(S.read_text());M=[]
    for a,b,c,d in product(range(-2,3),repeat=4):
        if abs(a*d-b*c)!=1 or next(z for z in(a,b,c,d)if z)<0:continue
        M.append((a,b,c,d))
    n=len(M);P=np.array(M,dtype=np.int64).reshape(-1,2,2)
    I=np.array([[[d,-b],[-c,a]]for a,b,c,d in M],dtype=np.int64)*np.array([a*d-b*c for a,b,c,d in M],dtype=np.int64)[:,None,None]
    W0=np.stack([U,V0,C])
    Hx=(P[None,:,None,None]@W0[:,None,None]@I[None,None,:,None]).reshape(3,n,n,7,2,2)
    X=np.zeros_like(Q)
    rows=[]
    for k in range(48):
        G0=[];Ns=[];Gs=[];L0=[]
        for a in range(3):
            F0=Hx[a].reshape(n*n,7,4) if a<2 else Hx[a].transpose(0,1,2,4,3).reshape(n*n,7,4)
            Z=np.einsum('tku,buq->tkbq',F0,R[k,a])if a<2 else np.einsum('bqu,tku->tkbq',R[k,a],F0)
            O=np.empty((n*n,7,64),dtype=np.int64);O[:,:,ix]=Z.reshape(n*n,7,64)
            B=O.reshape(n*n,7,8,8)
            P0=G[a]@B@J[(a+1)%3] if a<2 else (G[2]@B.transpose(0,1,3,2)@J[0]).transpose(0,1,3,2)
            Bo=P0.reshape(n,n,7,64)
            G0.append(Bo);Ns.append(np.count_nonzero(Bo,axis=(2,3)))
            Gs.append(np.max(abs(Bo),axis=(2,3))<=1)
        isok=Gs[0][:,:,None]&Gs[1][None,:,:]&Gs[2].T[:,None,:]
        old=tuple(M.index(tuple(v))for v in info['slots'][k]['gauges'])
        u,v,w=old
        assert np.array_equal(np.stack((G0[0][u,v],G0[1][v,w],G0[2][w,u]),axis=1),Q[k])
        cost=Ns[0][:,:,None]+Ns[1][None,:,:]+Ns[2].T[:,None,:]
        opt=np.where(isok,cost,cost+10000)
        if int(cost[old])==int(opt.min()):p=old # avoid altering terms for no benefit
        else:p=tuple(map(int,np.unravel_index(opt.argmin(),opt.shape)))
        u,v,w=p
        X[k]=np.stack((G0[0][u,v],G0[1][v,w],G0[2][w,u]),axis=1)
        rows.append(dict(slot=k,allowed_gauges=int(isok.sum()),old=int(cost[old]),new=int(cost[p]),gauges=[M[i]for i in p]))
        print(k,rows[-1]['allowed_gauges'],rows[-1]['old'],rows[-1]['new'],flush=True)
    F0=X.reshape(336,3,64)
    assert np.max(abs(F0))==1 and np.all(F0.any(axis=2))
    E=np.einsum('ti,tj,tk->ijk',*F0.transpose(1,0,2))
    for i,j,k in product(range(8),repeat=3):E[8*i+j,8*j+k,8*i+k]-=1
    assert not np.count_nonzero(E)
    O=dict(shape=[8,8,8],rank=336,coefficient_set=[-1,0,1],term_factors=F0.tolist(),old_sha=hashlib.sha256(W.read_bytes()).hexdigest(),
      integral_block_source_sha=hashlib.sha256(T.read_bytes()).hexdigest(),local_gauges=rows,nonzero_by_leg=np.count_nonzero(F0,axis=(0,2)).tolist(),exact=int(E.size))
    p=H/'8x8x8-r336-ZT-local-polish.json.gz';p.write_bytes(gzip.compress((json.dumps(O,separators=(',',':'))+'\n').encode(),mtime=0))
    print(p,hashlib.sha256(p.read_bytes()).hexdigest(),int(np.count_nonzero(F0)),flush=True)
if __name__=='__main__':main()
