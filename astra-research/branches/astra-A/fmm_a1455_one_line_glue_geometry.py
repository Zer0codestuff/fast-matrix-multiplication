"""Measure exact slice-annihilator geometry of the 14+7 decomposition glued along one ray per mode."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1454_cyclic_seven_surgery import lift_basis
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
def main():
 H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
 X={tuple(t):Q(v)for t,v in H['core_physical']};V=tensor([[{i:Q(v)for i,v in W}for W in F]for F in H['formula']])
 T=X.copy();m.add(T,V,1)
 P=[]
 for h in range(3):
    A=lift_basis(X,h);B=lift_basis(V,h);_,K=dependencies([*A,*B]);assert len(K)==1
    L={}
    for i,c in K[0].items():
        if i<len(A):m.add(L,A[i],c)
    print(h,'shared',L,flush=True)
    assert L
    out=sp.Matrix([[sp.Rational(L.get(i,0))for i in range(36)]]).nullspace()
    P.append(out)
 R=[]
 for J in [*it.combinations(range(3),1),*it.combinations(range(3),2),tuple(range(3))]:
    out=[]
    for U in (X,V,T):
        Y={t:sp.Rational(v)for t,v in U.items()}
        for h in J:Y=project(Y,h,P[h])
        Z,d=compact({t:Q(v)for t,v in Y.items()});r,_=commutator(Z,d,23);K=[]
        for h in range(3):
            for p in range(1,min(d[h],4)):
                r0,v=koszul(Z,d,h,p);r=max(r,r0);K.append([h,p,r0,v])
        out.append(dict(shape=d,lower=r,koszul=K,tensor=[[t,str(v)]for t,v in Z.items()]))
    print(J,[(A['shape'],A['lower'])for A in out],flush=True);R.append(dict(quotient=J,comp=out))
 with Path('FMM-A1455-one-line-glue-geometry-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
