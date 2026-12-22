"""Materialize all reachable rank14 dense-core completions from exact two-mode substitutions."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1454_cyclic_seven_surgery import lift_basis
from fmm_a1240_pole_packet_ranks import marginal_pivots
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1238_portal_parallel_exact_rebase import show
def dot(A,B):return sum(u*B.get(i,0)for i,u in A.items())
def atom(F,c):
    G=[W.copy()for W in F]
    G[0]={i:v*c for i,v in F[0].items()if v*c}
    return G
def normalizations(A):
    tt=tensor(A);R=[]
    if not tt:return []
    for h in range(3):
        F=lift_basis(tt,h);J=marginal_pivots(tt)[h]
        R.append((F,J,[{i:V[j]for i,j in enumerate(J)if j in V}for V in F]))
    Z=[]
    for A0 in A:
        A1=[]
        for h,(F,J,B) in enumerate(R):
            V={i:A0[h][j]for i,j in enumerate(J)if j in A0[h]};q=coordinate_target(B,V)
            assert q is not None
            W={}
            for i,c in q.items():m.add(W,F[i],c)
            A1.append(W)
        if all(A1):Z.append(A1)
    assert tensor(Z)==tt
    return Z
def main():
 H=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text())
 D=next(a for a in json.loads(Path('FMM-A1426-dense-rankone-scalar-block-peeling-result.json').read_text())if a['idx']==1)
 U=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
 Z=[[{i:Q(v)for i,v in W}for W in F]for F in U['formula']]
 core={tuple(t):Q(v)for t,v in U['core_physical']}
 S=m.evaluation(m.A['base']);F=[S[i]for i in H['small']];P=marginal_pivots(tensor(F));R=[(F,[])]
 for A,C in zip(Z,D['pins']):
    T0=tensor([*R[0][0],atom(A,-1)]);R0={}
    for F,trace in R:
      for j0 in (0,1):
        a,u=C['duals'][j0];b,v=C['duals'][1-j0]
        u={i:Q(z)for i,z in zip(P[a],u)if Q(z)};v={i:Q(z)for i,z in zip(P[b],v)if Q(z)}
        assert dot(A[a],u)and dot(A[b],v)
        for k,G in enumerate(F):
            c=dot(G[a],u)
            if not c:continue
            R1=[]
            for j,B in enumerate(F):
                if j==k:continue
                W=[V.copy()for V in B]
                m.add(W[a],G[a],-dot(W[a],u)/c)
                m.add(W[b],A[b],-dot(W[b],v)/dot(A[b],v))
                if all(W):R1.append(W)
            assert tensor(R1)==T0
            R2=canon(normalizations(R1));assert tensor(R2)==T0
            R0.setdefault(factor_key(R2),(R2,trace+[[j0,k]]))
    R=list(R0.values())
    P=[[P[h][i]for i in J]for h,J in enumerate(C['projection'])]
    print('variants',len(R),'widths',sorted(set(len(q)for q,_ in R)),flush=True)
 O=[F for i,F in enumerate(S)if i not in H['large']]; asserts=[]
 for j,(A,t) in enumerate(R):
    assert len(A)==14 and tensor(A)==core
    T=[*O,*Z,*A];assert len(T)==153 and m.brent(T)==36**3
    r=[show(T,h)for h in range(3)]
    # Save every genuinely distinct full formula, in this local branch only.
    F=dict(which=j,substitution=t,grid=[[i,k]for i,k,z in r],has_grid_kernel=any(z for i,k,z in r))
    m.dump_tape(f'FMM-A1457-full-r153-core-variant-{j}.json',T,F.copy())
    asserts.append(F);print(F,flush=True)
 with Path('FMM-A1457-materialize-fourteen-result.json').open('x')as file:json.dump(asserts,file,indent=2)
if __name__=='__main__':main()
