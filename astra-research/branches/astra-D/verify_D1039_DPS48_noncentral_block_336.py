#!/usr/bin/env python3
"""Materialize and replay noncentral twisted block 8×8×8 multiplication."""
from pathlib import Path
from fractions import Fraction as Q
import json,hashlib
import numpy as np
from itertools import product
from math import lcm,gcd
from functools import reduce

def main():
 P=Path('scout-D1037-DPS48-noncentral-golden-block-integer-tape.json');X=json.loads(P.read_text())
 # Products p1..p7 in standard Strassen order.
 A=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.int64)
 B=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.int64)
 C=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.int64)
 K=np.einsum('ti,tj,tk->ijk',A,B,C).reshape((2,)*6)
 E=np.zeros((2,)*6,np.int64)
 for i,j,k in product(range(2),repeat=3):E[i,j,j,k,i,k]=1
 assert np.array_equal(K,E)
 order=np.array([8*(2*i+r)+2*j+s for i,j,r,s in product(range(4),range(4),range(2),range(2))])
 O=[];D=[]
 for h,r in enumerate(X['all_primitive_outer_map_contents']):
    Fs=np.array(r['integer_primitive_outer_maps'],np.int64);assert Fs.shape==(3,16,4,4)
    T0=np.einsum('ku,buq->kbq',A,Fs[0])
    T1=np.einsum('ku,buq->kbq',B,Fs[1])
    T2=np.einsum('bqu,ku->kbq',Fs[2],C)
    raw=np.stack((T0,T1,T2),axis=1).reshape(7,3,64)
    Q0=np.empty_like(raw);Q0[:,:,order]=raw
    for Z in Q0:
       d=Q(r['content'])
       for v in Z:
          g=gcd(*map(int,v));assert g
          v//=g;d*=g
       O.append(Z.tolist());D.append(d)
 assert len(O)==336
 s=lcm(*(q.denominator for q in D))
 Y=np.array(O,np.int64)
 Y[:,0,:]*=np.array([int(q*s)for q in D],np.int64)[:,None]
 bound=sum(int(np.max(np.abs(f[0])))*int(np.max(np.abs(f[1])))*int(np.max(np.abs(f[2])))for f in Y)
 assert bound<2**62
 R=np.einsum('ti,tj,tk->ijk',*Y.transpose(1,0,2)).reshape((8,)*6)
 Target=np.zeros_like(R)
 for i,j,k in product(range(8),repeat=3):Target[i,j,j,k,i,k]=s
 assert np.array_equal(R,Target),(s,np.count_nonzero(R-Target))
 P0=dict(denominator=s,exact_Brent_coefficients=64**3,all_336_terms_active=True,
    active_terms_mod2=sum(all(np.any(v%2)for v in L)for L in Y),coefficient_encoding='factor0 divided by denominator; U,V,W output not cyclic transpose',
    term_factors=Y.tolist(),max_absolute_coefficient_bound=bound,dag_leaves=48,inner_rank=7)
 out=Path('verify-D1039-DPS48-noncentral-golden-block-rank336.json')
 b=json.dumps(P0,separators=(',',':'))+'\n';out.write_text(b)
 print(out,hashlib.sha256(b.encode()).hexdigest(),s,P0['active_terms_mod2'],bound,flush=True)
if __name__=='__main__':main()
