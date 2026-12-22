"""Exact projective necessary C-factor loci for six A1787 rank11 candidates.
Two 7×6×4 representatives; sectors are physically checked before reduction.
"""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1834_exceptional_near_c_factor_forced_rank_drop_loci import matrix,ideal,compactAB
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1846_exceptional_near_isomorphism_census import iso
from fmm_a1823_affine_near_block_koszul_robustness import decode

def packets():
 S,I,E,V=frame()
 hits=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 D=json.load(open('FMM-A1779-projected-lost-components-exact-rank-result.json'))
 for X in D:
  g=X['component_support'].index(True);a=X['projected_axis'];a0=decode(X['lost']);W=[hits[g],hits[g+3]]
  # Record physical basis and keep any relative coefficients, including
  # all six lost-line-normal-form directions for the two affine conditions.
  P0=pivots([a0]);G=[(a+j)%3 for j in range(3)]
  F=[[[residue(S[i][h],P0)if h==a else S[i][h]for h in G]for i in J]for J in W]
  axC=G[2];B=list(pivots(S[i][axC]for J in W for i in J).values());assert len(B)==4
  assert [len(pivots(x[h]for Q in F for x in Q))for h in range(3)]==[7,6,4]
  assert [sum(len(pivots(x[h]for x in Q))for Q in F)for h in (0,1)]==[7,6]
  U=[[[*x[:2],coordinate_target(B,x[2])]for x in Q]for Q in F]
  assert all(f[2] is not None for bank in U for f in bank)
  yield X,S,G,W,B,U

def main():
 P=list(packets());R=[]
 N=[compact(tensor([f for U in x[-1]for f in U if all(f)]))[0]for x in P]
 eq=[]
 for j in range(len(P)):
  y=0 if j<3 else 3
  match=iso(N[j],N[y],(7,6,4));assert match
  eq.append(dict(I=P[j][0]['I'],representative=P[y][0]['I'],**match))
 for j in (0,3):
  X,S,G,W,B,U=P[j]
  sectors=[];p=sp.symbols('p q r')
  for F in U:
   T,a,b=compactAB(F);assert a in (3,4) and b==3
   M=[]
   for h in range(4):
    Z=matrix(T,a,b,h,p);I,n=ideal(Z,p,8 if a==3 else 9)
    M.append(dict(pivot=h,n=n,ideal=I))
    print(X['I'],a,h,n,I,flush=True)
   sectors.append(dict(a=a,b=b,locus=M,T=[[i,j,k,str(x)]for (i,j,k),x in sorted(T.items())]))
  R.append(dict(I=X['I'],sectors=sectors,C_basis=[[[i,str(x)]for i,x in sorted(f.items())]for f in B]))
 with Path('FMM-A1957-isolated-nine-C-factor-locus-result.json').open('x')as file:
  json.dump(dict(equivalence=eq,loci=R),file,indent=2)
if __name__=='__main__':main()
