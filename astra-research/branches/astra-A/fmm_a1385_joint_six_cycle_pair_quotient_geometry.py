"""Recover the three common 3D pin quotients and the exact missing-coordinate triads."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables,norm
from fmm_a1334_independent_spectral_pin_replay import readtensor

def project(T,h,B):
    V=co.defaultdict(lambda:sp.Integer(0))
    for t,z in T.items():
        for j,u in enumerate(B):
            if u[t[h]]:V[(*t[:h],j,*t[h+1:])]+=z*u[t[h]]
    return {t:z for t,z in V.items()if z}
def span(T,h,dims):
    D=co.defaultdict(lambda:sp.zeros(dims[h],1))
    for t,z in T.items():D[(*t[:h],*t[h+1:])][t[h]]=z
    return sp.Matrix.hstack(*D.values()).columnspace()
def pair_slices(T,h,g,shape):
    b=3-h-g
    M=[sp.zeros(shape[h],shape[g])for _ in range(shape[b])]
    for t,v in T.items():M[t[b]][t[h],t[g]]=v
    return M

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual'])
 R=tables();Q=[sp.Matrix([u for u,*v in R[h]]).nullspace()for h in range(3)]
 spaces=[None]*3;F=[]
 for a,b in it.combinations(range(3),2):
    W=project(project(T,a,Q[a]),b,Q[b]);d=[9]*3;d[a]=d[b]=5
    for h in (a,b):
        V=sp.Matrix.hstack(*span(W,h,d));assert V.cols==3
        if spaces[h] is None:spaces[h]=V
        else:assert sp.Matrix.hstack(V,spaces[h]).rank()==3
 for a,b in it.combinations(range(3),2):
    P=[]
    for h in (a,b):
        V=spaces[h];J=list(V.T.rref()[1]);P.append([Q[h][i]for i in J])
    W=project(project(T,a,P[0]),b,P[1]);d=[9]*3;d[a]=d[b]=3
    S=sp.Matrix([list(w)for w in pair_slices(W,a,b,d)]);assert S.rank()==6
    U=[v.reshape(3,3)for v in S.nullspace()]
    x=sp.symbols('x:3');M=sum((z*A for z,A in zip(x,U)),sp.zeros(3))
    G=sp.groebner([M.extract(i,j).det()for i,j in it.product(it.combinations(range(3),2),repeat=2)],*x)
    print(a,b,'dual rankone equations',G.exprs,flush=True)
    F.append(dict(axes=[a,b],annihilator=[A.tolist()for A in U],rank1_equations=list(map(str,G.exprs)),pivots=[list(spaces[h].T.rref()[1])for h in (a,b)]))
 with Path('FMM-A1385-joint-six-cycle-pair-quotient-geometry-result.json').open('x')as file:
    json.dump(dict(pair=F,common=[A.tolist()for A in spaces]),file,default=str,indent=2)
if __name__=='__main__':main()
