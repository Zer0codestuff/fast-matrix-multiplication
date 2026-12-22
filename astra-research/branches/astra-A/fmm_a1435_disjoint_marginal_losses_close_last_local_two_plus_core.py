"""Find sequential physical projections with disjoint rank charges, retaining the rank-17 core."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import addatom
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import reductions,readtensor

def main():
 H=json.loads(Path('FMM-A1366-two-plus-core-slice-basis-pilot-result.json').read_text())['open']
 A=H[1]['indices'];B=H[4]['indices'];assert len(A)==17 and len(B)==21 and set(A)<=set(B)
 D=sorted(set(B)-set(A));S=m.evaluation(m.A['base'])
 T={};U={}
 for i in B:addatom(T,S[i])
 for i in A:addatom(U,S[i])
 T={t:sp.Rational(v)for t,v in T.items()};U={t:sp.Rational(v)for t,v in U.items()}
 dim=lambda X:list(map(len,reductions(X)[1]))
 d=dim(T);u=dim(U);R=[]
 for h,g in it.permutations(range(3),2):
    for J in it.combinations(D,2):
        K=[j for j in D if j not in J]
        P=sp.Matrix([[sp.Rational(S[i][h].get(j,0))for j in range(36)]for i in J]).nullspace()
        Q=sp.Matrix([[sp.Rational(S[i][g].get(j,0))for j in range(36)]for i in K]).nullspace()
        V=project(T,h,P);W=project(V,g,Q)
        U0=project(project(U,h,P),g,Q)
        assert W==U0
        e=dim(V);f=dim(W); loss=d[h]-e[h]+e[g]-f[g]
        if f==u and loss>=4:
            print('CLOSED',h,J,g,K,'dimensions',d,e,f,'charges',d[h]-e[h],e[g]-f[g],flush=True)
            R.append(dict(mode_first=h,slots_first=J,mode_second=g,slots_second=K,shape=d,intermediate=e,final=f,original_subcore=u,
                          rank_charges=[d[h]-e[h],e[g]-f[g]],phys_projection=[[[str(z)for z in v]for v in W0]for W0 in (P,Q)]))
 assert R
 with Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').open('x')as file:json.dump(dict(small=A,large=B,extra=D,certificates=R),file,indent=2)
if __name__=='__main__':main()
