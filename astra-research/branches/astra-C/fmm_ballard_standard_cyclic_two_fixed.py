"""Standard cyclic 7+2 seed from Ballard–Ikenmeyer–Landsberg–Ryder §2.4."""
from itertools import product
from pathlib import Path
import numpy as np
from sympy import Matrix
import argparse,json
def seed():
    # https://arxiv.org/abs/1801.00843, §2.4, eqs. (12)-(20).
    F=np.array([
      [[1,0,0],[0,0,1],[0,0,1]],
      [[0,0,0],[0,1,-1],[0,0,0]],
    ]).reshape(2,9)
    U=np.array([
      [[[0,1,0],[0,0,1],[0,0,0]],[[0,0,0],[0,1,-1],[0,1,-1]],[[0,0,0],[1,0,-1],[0,0,0]]],
      [[[0,-1,1],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,0,1]],[[0,0,0],[0,0,0],[1,0,0]]],
      [[[1,0,0],[1,0,0],[0,0,0]],[[0,-1,1],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,1,0]]],
      [[[1,0,0],[0,0,1],[0,0,0]],[[0,1,0],[0,0,1],[0,0,1]],[[0,0,0],[1,0,-1],[0,1,-1]]],
      [[[1,0,0],[0,0,0],[0,0,0]],[[0,0,1],[0,0,1],[0,0,1]],[[0,0,0],[0,0,0],[1,-1,0]]],
      [[[0,0,0],[0,0,1],[0,0,0]],[[0,1,0],[0,1,0],[0,1,0]],[[0,0,0],[-1,1,0],[0,0,0]]],
      [[[0,0,0],[0,0,1],[0,0,1]],[[1,0,0],[1,0,0],[1,0,0]],[[-1,1,0],[0,0,0],[0,0,0]]],
    ]).reshape(7,3,9)
    T=np.einsum('ia,ib,ic->abc',F,F,F)
    for k in range(3):
        q=np.roll(U,k,axis=1);T+=np.einsum('ia,ib,ic->abc',q[:,0],q[:,1],q[:,2])
    E=np.zeros((9,9,9),dtype=np.int64)
    for i,j,k in product(range(3),repeat=3):E[3*i+j,3*j+k,3*k+i]=1
    assert np.array_equal(T,E)
    return F,U
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    X,Y=seed();I=np.eye(3,dtype=int).ravel()
    D=dict(cubes=X.tolist(),orbits=Y.tolist(),trace_cubes=(X@I).tolist(),trace_orbits=(Y@I).tolist(),
           wedge_ranks=[Matrix(y.tolist()).rank() for y in Y],
           verified_tensor_entries=729,source='https://arxiv.org/abs/1801.00843')
    Path(a.out).write_text(json.dumps(D,indent=2));print({k:v for k,v in D.items() if k not in ('cubes','orbits')})
