"""Locate bridge factor subspaces; test protected projections of both width10 sides."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 U=[[F for j in I for F in M[j]]for I in (range(7),range(7,14))];assert len(M[14])==1
 W={15:Q(1),20:Q(1)};Q0=[[],[]]
 for h in range(3):
    C=[list(pivots(F[h]for F in V).values())for V in U]
    D0=list(pivots([*C[0],*C[1]]).values());assert list(map(len,C))==[7,7] and len(D0)==13
    assert all(not residue(W,pivots(A))for A in C)
    z=coordinate_target([*C[0],*C[1]],M[14][0][h]);assert z is not None
    F0={};F1={}
    for i,c in z.items():
        if i<7:m.add(F0,C[0][i],c)
        else:m.add(F1,C[1][i-7],c)
    D0=F0.copy();m.add(D0,F1,1);assert D0==M[14][0][h]
    assert len(pivots([F0,W]))==len(pivots([F1,W]))==2
    print('h',h,'bridge',M[14][0][h],'side parts',F0,F1,flush=True)
    Q0[0].append(F0);Q0[1].append(F1)
 R=[]
 for i,A in enumerate(U):
    X=tensor(A);Q1=[sp.Matrix([[sp.Rational(V.get(j,0))for j in range(36)]for V in [W,Q0[i][h]]]).nullspace()for h in range(3)]
    H0=[]
    for J in [*it.combinations(range(3),1),*it.combinations(range(3),2),tuple(range(3))]:
        Z={t:sp.Rational(v)for t,v in X.items()}
        for h in J:Z=project(Z,h,Q1[h])
        V,d=compact({t:Q(v)for t,v in Z.items()});r,c=commutator(V,d,10);K=[]
        for h in range(3):
            for p in range(1,min(d[h],4)):
                l,v=koszul(V,d,h,p);r=max(r,l);K.append([h,p,l,v])
        print(i,J,d,r,flush=True);H0.append(dict(quotient=J,shape=d,lb=r,comm=c,koszul=K))
    R.append(dict(side=i,part=[{j:str(v)for j,v in W0.items()}for W0 in Q0[i]],protected=H0))
 with Path('FMM-A1479-mixed-bridge-subspace-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
