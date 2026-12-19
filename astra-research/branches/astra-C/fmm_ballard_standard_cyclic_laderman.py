"""Standard cyclic 6+5 Laderman seed from Ballard–Ikenmeyer–Landsberg–Ryder §2.3."""
from itertools import product
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_laderman_internal import laderman,prim
import argparse,json

def seed():
    # Gauge to the standard external cycle, using the conventions of laderman().
    # See Ballard–Ikenmeyer–Landsberg–Ryder, arXiv:1801.00843, §2.3.
    T=laderman()
    p=np.eye(3,dtype=np.int64)[[1,0,2]]
    e=np.diag([-1,1,1])
    U=np.array([(p@x,y@e@p,p@e@z@p) for x,y,z in T]).reshape(23,3,9)
    E=np.zeros((9,9,9),dtype=np.int64)
    for i,j,k in product(range(3),repeat=3):E[3*i+j,3*j+k,3*k+i]=1
    assert np.array_equal(np.einsum('ia,ib,ic->abc',U[:,0],U[:,1],U[:,2]),E)
    prim0=lambda q:tuple(prim(x) for x in q)
    S={prim0(t):i for i,t in enumerate(U)}
    assert len(S)==23
    cube=[];orb=[];ix=[];seen=set()
    for i,X in enumerate(U):
      if i in seen:continue
      A0=np.einsum('i,j,k->ijk',*X)
      if len(set(prim0(X)))==1:
        v=np.array(prim(X[0]));q=np.flatnonzero(v)[0]
        s=int(np.prod(X[:,q]))
        assert abs(s)==1
        cube.append(s*v);seen.add(i);ix.append((i,))
        continue
      Q=[]
      for k in range(3):
        q=np.roll(X,k,axis=0);j=S[prim0(q)];Q.append(j);seen.add(j)
        assert np.array_equal(np.einsum('i,j,k->ijk',*U[j]),np.einsum('i,j,k->ijk',*q))
      orb.append(X);ix.append(tuple(Q))
    X=np.array(cube);Y=np.array(orb)
    assert X.shape==(5,9) and Y.shape==(6,3,9)
    assert len(seen)==23
    return X,Y,ix

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('--out',required=True);a=P.parse_args()
    X,Y,ix=seed();I=np.eye(3,dtype=int).ravel()
    D=dict(cubes=X.tolist(),orbits=Y.tolist(),std_cycles=ix,
           trace_cubes=(X@I).tolist(),trace_orbits=(Y@I).tolist(),
           wedge_ranks=[Matrix(y.tolist()).rank() for y in Y],
           verified_tensor_entries=729,source='https://arxiv.org/abs/1801.00843')
    Path(a.out).write_text(json.dumps(D,indent=2));print({k:v for k,v in D.items() if k not in ('cubes','orbits')})
