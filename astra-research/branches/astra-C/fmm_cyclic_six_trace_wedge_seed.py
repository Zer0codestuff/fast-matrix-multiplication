"""Six actual trace-active Cartan wedges in a split Cartan gauge."""
from itertools import product,combinations,permutations
from pathlib import Path
import numpy as np
from sympy import Matrix
import argparse,json

def seed(q0=1,q1=1):
    E=np.eye(9,dtype=np.int64)
    I=E[0]+E[4]+E[8]
    d=[3*E[0]-I,3*E[4]-I,3*E[8]-I]
    p=[E[1],E[5],E[6]];n=[E[3],E[7],E[2]]
    al=[E[0]-E[4],E[4]-E[8],E[8]-E[0]]
    # Multiply trace-one height vectors by 3. An opposite pair has equal D-components.
    k=[p[2]/q0,0*p[0],n[0]/q1]
    bp=[I/3,I/3,I/3-al[1]+al[2]]
    bn=[I/3-al[0],I/3-al[1],I/3-al[1]]
    v=[n[0]+q0*p[1],n[1]+q0*p[0],n[2],
       p[0],p[1]+q1*n[2],p[2]+q1*n[1]]
    t=[B+w for B,w in zip(bp,k)]+[B+w for B,w in zip(bn,k)]
    return np.array([[x,y,z] for x,y,z in zip(t,p+n,v)])
def tensor(U):
    f=np.zeros((9,9,9))
    for k in range(3):
        q=np.roll(U,k,axis=1)
        f+=np.einsum('ia,ib,ic->abc',q[:,0],q[:,1],q[:,2])
    return f
def verify(S):
    U=np.round(S*3).astype(np.int64)
    assert np.max(np.abs(U-3*S))<1e-10
    E=np.zeros((9,9,9),dtype=np.int64)
    for i,j,k in product(range(3),repeat=3):E[3*i+j,3*j+k,3*k+i]=1
    V=np.zeros_like(E)
    for k in range(3):
        q=np.roll(U,k,axis=1);V+=np.einsum('ia,ib,ic->abc',q[:,0],q[:,1],q[:,2])
    assert np.array_equal(V-V.transpose(0,2,1),27*(E-E.transpose(0,2,1)))
    A=np.eye(3).ravel()
    assert np.array_equal(U@A,np.tile(np.array([[3,0,0]]),(6,1)))
    assert all(Matrix(Q.tolist()).rank()==3 for Q in U)
    return dict(numerator=U.tolist(),denominator=3,checks=729,n_wedges=6,all_trace_active=True)
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    Q=verify(seed())
    Path(a.out).write_text(json.dumps(Q,indent=2));print({k:v for k,v in Q.items() if k!='numerator'})
