"""Recognize clean six-pin geometry of the dense-peeled seventeen-term core."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1413_clean_slice_catalogue_new_cores import exact_catalogue,search
from fmm_a1334_independent_spectral_pin_replay import readtensor
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project,span,pair_slices
from fmm_a1383_pair_pin_flattening_kernel_constraints import mat,kernel
from fmm_a1380_odd_saturation_cyclic_profile_csp import norm
def dense(W,n):return sp.Matrix([sp.Rational(W.get(i,0))for i in range(n)])
def main():
 H=json.loads(Path('FMM-A1426-dense-rankone-scalar-block-peeling-result.json').read_text())[0];d=H['shape'];T=readtensor(H['tensor'])
 A=exact_catalogue(T,d);J,_=search(A,d);assert len(A)==len(J)==6
 E=[];pin=[[]for _ in range(3)];L0=[[]for _ in range(3)]
 for j in J:
    h,Z,_=A[j];L0[h].append(dense(Z[h],9));P=[]
    u={}
    for g in range(3):
        if g!=h:
            v=dense(Z[g],9);pin[g].append(v);u[g]=v
    E.append(u)
 Q=[sp.Matrix([list(v)for v in W]).nullspace()for W in pin]
 spaces=[None]*3;F=[]
 for a,b in it.combinations(range(3),2):
    W=project(project(T,a,Q[a]),b,Q[b]);ds=[9]*3;ds[a]=ds[b]=len(Q[a])
    for h in (a,b):
        V=sp.Matrix.hstack(*span(W,h,ds));assert V.cols==3
        if spaces[h] is None:spaces[h]=V
        else:assert sp.Matrix.hstack(V,spaces[h]).rank()==3
 C=[[Q[h][i]for i in spaces[h].T.rref()[1]]for h in range(3)]
 for a,b in it.combinations(range(3),2):
    W=project(project(T,a,C[a]),b,C[b]);ds=[9]*3;ds[a]=ds[b]=3
    S=sp.Matrix([list(w)for w in pair_slices(W,a,b,ds)]);assert S.rank()==6
    U=[v.reshape(3,3)for v in S.nullspace()]
    x=sp.symbols('x:3');M=sum((z*A for z,A in zip(x,U)),sp.zeros(3))
    G=sp.groebner([M.extract(i,j).det()for i,j in it.product(it.combinations(range(3),2),repeat=2)],*x)
    print(a,b,'dual rankone equations',G.exprs,flush=True)
    F.append(dict(axes=[a,b],annihilator=[A.tolist()for A in U],rank1_equations=list(map(str,G.exprs))))
 W=T.copy()
 for h in range(3):W=project(W,h,C[h])
 print('central',W,flush=True)
 for h in range(3):
    allpins=sp.Matrix.hstack(*pin[h]);print('h',h,'pin rank',allpins.rank(),'L0 dim',len(L0[h]),flush=True)
 with Path('FMM-A1427-seventeen-core-six-pin-wire-geometry-result.json').open('x')as file:
    json.dump(dict(pair=F,pin=[[[str(z)for z in v]for v in B]for B in pin],
                    clean=[[[str(z)for z in v]for v in B]for B in L0],centers=[[[str(z)for z in v]for v in B]for B in C],
                    edges=[{g:[str(z)for z in v]for g,v in A.items()}for A in E],central=[[t,str(z)]for t,z in W.items()]),file,default=str,indent=2)
if __name__=='__main__':main()
