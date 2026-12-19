"""Exact 24-term witness for the single-active-vertex internal involution."""
import argparse,glob,json,hashlib
from itertools import product
from pathlib import Path
import numpy as np
from fmm_involution_hk_circuit import TRUTH
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    file=Path(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/known/alpha_tensor/2x3x3_m15_ZT.json')[0])
    J=json.loads(file.read_text())
    A,Y,C=(np.asarray(J[k],dtype=int) for k in 'uvw')
    assert (A.shape,Y.shape,C.shape)==((15,6),(15,9),(15,6))
    U=np.zeros((24,3,9),dtype=int)
    U[:15,0,:6]=A;U[:15,1,:9]=Y;U[:15,2,[0,1,3,4,6,7]]=C
    for p,(b,c) in enumerate(product(range(3),repeat=2),15):
        U[p,0,6+b]=U[p,1,3*b+c]=U[p,2,3*c+2]=1
    V=np.einsum('ia,ib,ic->abc',U[:,0],U[:,1],U[:,2])
    assert np.array_equal(V,TRUTH)
    sig=np.ones((3,9),dtype=int);sig[0,6:]=-1;sig[2,[2,5,8]]=-1
    # In fact each summand is fixed as a tensor, not just its projective point.
    E=np.einsum('ia,ib,ic->iabc',U[:,0],U[:,1],U[:,2]);W=U*sig[None,:,:]
    assert np.array_equal(E,np.einsum('ia,ib,ic->iabc',W[:,0],W[:,1],W[:,2]))
    Path(a.out).write_text(json.dumps(dict(R=24,checked_tensor_coefficients=729,all_24_orbits_fixed=True,
                source=file.name,sha256=hashlib.sha256(file.read_bytes()).hexdigest(),factors=U.tolist()),indent=2))
    print('24 fixed orbit terms, exact')
