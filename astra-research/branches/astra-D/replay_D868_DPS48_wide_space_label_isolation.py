#!/usr/bin/env python3
"""Check the supplied D868 proof in characteristic zero, without CRT."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement
from math import gcd
import json,numpy as np
from scout_D868_DPS48_wide_space_label_isolation import data

def main():
    K,base,F=data();d=json.loads(Path('verify-D868-DPS48-wide-space-label-isolation.json').read_text())
    assert K==d['labels'];M=base+[x for C in F for x in C]
    I=d['ambient_basis_indices'];assert I[:24]==list(range(24))
    B=np.array([M[i]for i in I],dtype=np.int64).reshape(36,16,16)
    u,v=np.array(list(combinations_with_replacement(range(36),2))).T
    G=[]
    for i,w in enumerate(d['gate_functionals']):
        vv=np.array(w['vector'],dtype=np.int64);G.append(vv)
        assert np.array_equal(vv[:24],w['den']*np.eye(24,dtype=np.int64)[i])
    R=[]
    for i,j,k,l,s in d['raw_minors_in_basis']:
        a,b,c,e=[B[:,x,y]for x,y in [(i,k),(j,l),(j,k),(i,l)]]
        raw=a[u]*b[v]-c[u]*e[v]+(u!=v)*(b[u]*a[v]-e[u]*c[v])
        assert all(raw%s==0)
        R.append(raw//s)
    R=np.array(R,dtype=object)
    for (i,j),cc in zip(combinations(range(24),2),d['ordered_gate_quad_certificates'],strict=True):
        a,b=G[i],G[j]
        W=(a[u]*b[v]+(u!=v)*b[u]*a[v]).tolist()
        s=gcd(*W);assert s
        if next(q for q in W if q)<0:s=-s
        X=np.zeros(len(R),dtype=object)
        for k,r in cc['coeff']:X[k]=r
        assert np.array_equal(X@R,np.array([cc['den']*(q//s)for q in W],dtype=object))
    print('D868 exact replay: 24 normalized gates, 589 minor rows, 276 rational identities, all PASS')
if __name__=='__main__':main()
