"""Audit whether the six rank-one slices persist under the unknown completion."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1432_independent_affine_wire_equivalence_replay import data,left_data,draw
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
from fmm_a1445_exact_finite_flip_breakpoints import read

def main():
    H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
    J=json.loads(Path('FMM-A1426-dense-rankone-scalar-block-peeling-result.json').read_text())[0]
    _,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
    import fmm_a1237_portal_native_shears as m
    Y=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text())
    F=m.evaluation(m.A['base'])
    Fc=data(H['core_physical']);P=marginal_pivots(tensor(F[i]for i in Y['small']))
    for z in J['pins']:P=[[P[h][i]for i in I]for h,I in enumerate(z['projection'])]
    z=[{i:j for j,i in enumerate(p)}for p in P]
    Z={tuple(n[i]for n,i in zip(z,t)):v for t,v in Fc.items()if all(i in n for i,n in zip(t,z))}
    assert Z==data(J['tensor'])
    L=[sp.Matrix([dict(H['formula'][0][2]).get(i,0)for i in p]).applyfunc(sp.Rational)for p in P]
    E,C=left_data(Z)
    print('L',L)
    R=[]
    for i,(A,c)in enumerate(zip(E,C)):
        h=next(h for h in range(3)if h not in A);g=(h+2)%3
        assert draw(Z,(h+1)%3,g,c)==A[(h+1)%3]*A[g].T
        lam=c.dot(L[h]);align=sp.Matrix.hstack(A[g],L[g]).rank()==1
        p=dict(pin=i,h=h,L_pair=g,test_L=str(lam),align=align,protects=lam==0 and align)
        R.append(p);print(p)
    with Path('FMM-A1520-completion-clean-pin-transport-result.json').open('x')as file:json.dump(dict(L=[list(map(str,f))for f in L],pins=R),file,indent=2)
if __name__=='__main__':main()
