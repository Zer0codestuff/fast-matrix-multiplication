#!/usr/bin/env python3
'''Jacobian ranks away from the public point on the four exact rank16 rational axes.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,numpy as np
from residual_public_rank16_exact_tangents import chart,D
from residual_public_rank16_obstructions import eliminate,mod
from residual_public_rank16_two_step import decode
from residual_public_rank16_verify_rational_curves import ev

def main():
    n='4x4x4_48_201';W,C,K=chart(n);A=json.loads((D/(n+'_public_rank16_verified_rational_curves_20_reparam.json')).read_text())+json.loads((D/(n+'_public_rank16_verified_rational_curves_20.json')).read_text());Z={}
    for t in A:Z.setdefault(tuple(t['direction']),t)
    Q0=[tuple(z) for z in product(range(8),repeat=3)];H=[]
    for k,t in Z.items():
        Y=decode(t['curves']);Z0=[]
        for x in (F(1),F(-1),F(2),F(-2),F(1,2),F(1,3)):
            G=[];bad=False
            for u in Y:
                R=[]
                for v in u:
                    S=[]
                    for a,b in v:
                        be=ev(b,x)
                        if not be:bad=True;break
                        S.append(ev(a,x)/be)
                    if bad:break
                    R.append(S)
                if bad:break
                G.append(R)
            if bad:continue
            p=65521;Z1=[[[mod(a,p) for a in b] for b in c] for c in G]
            C=np.array([[Z1[h][(m+1)%3][z[(m+1)%3]]*Z1[h][(m+2)%3][z[(m+2)%3]]%p if z[m]==j else 0 for z in Q0] for h,m,j in K],dtype=np.int64).T.copy()
            r,_,_=eliminate(C,p);Z0.append((str(x),r));print('axis',k,'point',str(x),'modular rank',r,flush=True)
        H.append({'axis':k,'ranks':Z0})
    (D/(n+'_public_rank16_jacobian_along_axes.json')).write_text(json.dumps(H,separators=(',',':'))+'\n')
if __name__=='__main__':main()
