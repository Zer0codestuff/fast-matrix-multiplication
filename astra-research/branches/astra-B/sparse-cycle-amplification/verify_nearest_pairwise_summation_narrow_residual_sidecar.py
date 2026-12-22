#!/usr/bin/env python3
"""Exhaustive nearest-sidecar and exact final parity verification."""
from itertools import product
from random import Random
import json
from pathlib import Path


def rn(k,d):
    q,r=divmod(k,d)
    return q+int(2*r>d or (2*r==d and q%2))


def sidecar(values):
    A=[(q,0,q) for q in values]
    m=1
    old=[q for q in values]
    gates=ties=0
    sidebits=0
    while len(A)>1:
        B=[]
        for (u,r,a),(v,t,b) in zip(A[::2],A[1::2]):
            c=r+t
            z,mid=divmod(u+v,2)
            if mid and (c>0 or c==0 and z%2):
                z+=1
            rnew=c+m*(u+v-2*z)
            assert abs(u+v-2*z)<=1
            assert rnew==a+b-2*m*z and abs(rnew)<=m
            B.append((z,rnew,a+b))
            gates+=1;ties+=mid
            sidebits+=abs(rnew).bit_length()+1
        A=B;m*=2
        old=[rn(a+b,2) for a,b in zip(old[::2],old[1::2])]
    Q,R,X=A[0]
    adjust=int(2*abs(R)==m and Q%2)
    result=Q+adjust*(1 if R>0 else -1)
    assert result==rn(X,m)
    assert abs(X-m*Q)==abs(X-m*result)
    return dict(result=result,nearest=Q,ordinary=old[0],root_residual=R,adjustment=adjust,
                gates=gates,ties=ties,sidecar_bits=sidebits)


def test():
    R=Random(5134968)
    agg=dict(cases=0,gates=0,ties=0,sidecar_bits=0,adjustments=0,ordinary_wrong=0)
    def one(x):
        a=sidecar(x)
        for k in ('gates','ties','sidecar_bits'):agg[k]+=a[k]
        agg['adjustments']+=a['adjustment']
        agg['ordinary_wrong']+=a['ordinary']!=a['result']
        agg['cases']+=1
    for s in product(range(-4,5),repeat=4):
        one(s)
    for r in (8,16,32,64,256,1024):
        for k in range(128):
            a=[R.randrange(-(1<<60),1<<60) for _ in range(r)]
            one(a)
    A=sidecar([0,1,2,3])
    assert (A['nearest'],A['result'],A['root_residual'])==(1,2,2)
    return dict(checks=agg,necessity_of_final_adjustment=A)


if __name__=='__main__':
    s=json.dumps(test(),indent=2,sort_keys=True)+'\n'
    Path('NEAREST-PAIRWISE-SUMMATION-NARROW-RESIDUAL-SIDECAR-REPLAY.json').write_text(s)
    print(s,end='')
