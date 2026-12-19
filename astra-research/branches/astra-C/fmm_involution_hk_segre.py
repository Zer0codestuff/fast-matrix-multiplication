"""Exact projective-chart discovery/verification for rank-one elements in an HK dictionary."""
import argparse,glob,json
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix,expand,groebner,symbols,QQ
from fmm_involution_hk_circuit import dense_source

def go_arrays(A,Y,C,verbose=False):
    T=Matrix(np.einsum('ia,ic->aci',A,C).reshape(36,11).tolist())
    assert T.rank()==11
    comps=T.T.nullspace()
    assert len(comps)==25
    out=[]
    x=symbols('x0:6');z=symbols('z0:6')
    for i,j in product(range(6),repeat=2):
        a=(0,)*i+(1,)+x[i+1:]; c=(0,)*j+(1,)+z[j+1:]
        var=x[i+1:]+z[j+1:]
        obs=sorted(set(expand(sum(v[6*u+w]*a[u]*c[w] for u,w in product(range(6),repeat=2))) for v in comps),key=str)
        if any(v.is_number and v!=0 for v in obs):G=[1]
        elif not var:G=[]
        else:G=[expand(h) for h in groebner(obs,var,order='grevlex',domain=QQ)]
        G=list(map(str,G))
        out.append(dict(i=i,j=j,generators=G))
        if verbose and G!=['1']:print(i,j,G,flush=True)
    return out

def go(path):return go_arrays(*dense_source(path)[:3])

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    names=sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))
    out=[dict(src=Path(f).name,charts=go(f)) for f in names]
    Path(a.out).write_text(json.dumps(out,indent=2))
