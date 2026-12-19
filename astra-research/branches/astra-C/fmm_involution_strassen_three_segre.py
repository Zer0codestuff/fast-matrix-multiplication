"""Audit rank-one points in each two-factor Strassen dictionary."""
import argparse,glob,json
from itertools import product
from pathlib import Path
import numpy as np
from sympy import Matrix,expand,groebner,symbols,QQ
from fmm_involution_hk_circuit import dense_source
from fmm_involution_hk_segre_verify import linear_branch

def normalized(z):
    p=next(x for x in z if x!=0)
    return tuple(str(x/QQ.convert(p)) for x in map(QQ.convert,z))

def section(A,C):
    m,s=len(A),A.shape[1];assert (m,s)==(7,4)
    T=Matrix(np.einsum('ia,ic->aci',A,C).reshape(s*s,m).tolist()); assert T.rank()==m
    ns=T.T.nullspace();assert len(ns)==s*s-m
    U={(normalized(u),normalized(v)) for u,v in zip(A.tolist(),C.tolist())}
    x=symbols('a:4'); z=symbols('c:4');out=[];hit=set()
    for i,j in product(range(s),repeat=2):
        a=(0,)*i+(1,)+x[i+1:];c=(0,)*j+(1,)+z[j+1:]
        var=x[i+1:]+z[j+1:]
        obs=sorted(set(expand(sum(v[s*u+w]*a[u]*c[w] for u,w in product(range(s),repeat=2))) for v in ns),key=str)
        if any(v.is_number and v!=0 for v in obs):G=[Matrix([1])[0]]
        elif not var:G=[]
        else:G=list(groebner(obs,var,order='grevlex',domain=QQ))
        roots=[]
        for vals,B in linear_branch(G,var):
            y=(0,)*i+(1,)+vals[:s-1-i];w=(0,)*j+(1,)+vals[s-1-i:]
            assert all(not getattr(t,'free_symbols',set()) for t in y+w)
            p=(normalized(y),normalized(w))
            assert p in U
            hit.add(p);roots.append(p)
        out.append(dict(i=i,j=j,generators=list(map(str,G)),points=roots))
    assert hit==U and len(U)==7
    return out

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    file=glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11_cr17_f6_cn26_ZT_reduced.json',recursive=True)[0]
    A,Y,C,_=dense_source(file)
    I=[i for i in range(11) if i not in (1,2,7,10)]
    X,M,Z=A[I,:4],Y[I],C[I][:,[0,1,3,4]]
    T=np.einsum('ia,ib,ic->abc',X,M,Z)
    assert all(T[a,b,c]==(a%2==b//2 and b%2==c//2 and c%2==a//2) for a,b,c in np.ndindex(*T.shape))
    out=[dict(sides=f,charts=section(V,W)) for f,V,W in [('XY',X,M),('YZ',M,Z),('ZX',Z,X)]]
    Path(a.out).write_text(json.dumps(out,indent=2));print('each pair: exactly seven points, 48 charts')
