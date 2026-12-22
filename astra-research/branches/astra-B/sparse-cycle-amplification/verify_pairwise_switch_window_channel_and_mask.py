#!/usr/bin/env python3
"""Finite rounded-product channel overlaps and exact Boolean midpoint mask."""
from fractions import Fraction as F
import itertools,json
from pathlib import Path
import numpy as np


def RNE_i(k,odd=False):
    a,r=divmod(k,2)
    return a+(r and (a%2==0 if odd else a%2==1))


def mask(inbits,select): 
    # 0 = correct odd word, 1 = usual wrong even word in the shifted chart.
    # Near the attractor one native ulp, shifted-even tie at selected pairs.
    A=[RNE_i(x+y,odd=i not in select) for i,(x,y) in enumerate(zip(inbits[::2],inbits[1::2]))]
    assert set(A)<= {0,1}
    while len(A)>1:A=[RNE_i(x+y) for x,y in zip(A[::2],A[1::2])]
    return A[0]


def check_mask():
    tuples=0
    for bits in itertools.product([0,1],repeat=8):
        for k in range(1,5):
            for sel in itertools.combinations(range(4),k):
                if not(sel):continue
                ans=not (any(bits[2*j]*bits[2*j+1]==0 for j in sel) or
                         any(bits[2*j]+bits[2*j+1]==0 for j in range(4) if j not in sel))
                assert int(ans)==mask(bits,set(sel))
                tuples+=1
    return tuples


def channel(H):
    I=np.arange(H,2*H,dtype=np.int64)
    UV=I[:,None]*I[None,:]
    G=np.where(UV<2*H*H,H,2*H)
    q,r=UV//G,UV%G
    V=(q+((2*r>G)|((2*r==G)&(q%2==1))))*(G//H)
    lo=int(V.min());size=int(V.max())-lo+1
    U=np.zeros((H,size),dtype=np.int64)
    for i in range(H):
        U[i]=np.bincount(V[i]-lo,minlength=size)
    active=(U.sum(axis=0)>0)
    cert=H
    Z=[]
    for j in range(H):
        x=j+H
        for k in range((7*H+4)//5-H,3*H//2-H+1):
            t=int(np.sum((U[j]>0)&(U[k]>0)))
            cert=min(cert,t)
    assert cert>=H//16
    assert np.max(U)<=3
    P=U[:,active]/H
    D=U[:,active].sum(axis=0)/H
    K=np.matmul(P/D[None,:],P.T)
    vals=np.linalg.eigvalsh(K)
    assert vals[-1]>1-1e-12 and vals[-2]<1
    return dict(H=H,overlap_min=cert,occupied_columns=int(active.sum()),second_eigen=float(vals[-2]))


def aligned_masses():
    # Finite positive table: supports 0,-1,-2, event orientation sums exact.
    T=[[3,1,2],[5,7,3],[2,4,8]]
    out=np.zeros((3,3),dtype=np.int64)
    for i,j,k,l in itertools.product(range(3),repeat=4):
        x,y=-RNE_i(-i-k),-RNE_i(-j-l)
        out[x,y]+=T[i][j]*T[k][l]
    # Subtract proven principal orientations and check remainder is nonnegative.
    p11=2*T[2][2]*T[0][0]+2*T[2][0]*T[0][2]
    p22=2*T[1][1]*T[2][2]+2*T[1][2]*T[2][1]
    p12=2*T[2][1]*T[0][2]+2*T[2][2]*T[0][1]
    assert out[1,1]==p11+2*T[1][2]*T[1][0]+2*T[2][1]*T[0][1]+T[1][1]**2
    assert out[2,2]>=p22 and out[1,2]>=p12
    return dict(p11=p11,p22=p22,p12=p12,whole_counts=out.tolist())


if __name__=="__main__":
    data=dict(mask_checks=check_mask(),channel=[channel(H) for H in [64,128,256,512]],
              aligned_toy=aligned_masses())
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2,sort_keys=True)+chr(10))
    print(json.dumps(data,indent=2))
