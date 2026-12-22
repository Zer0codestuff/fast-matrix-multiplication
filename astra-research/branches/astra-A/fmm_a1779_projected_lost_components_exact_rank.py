"""Smallest uncovered coupled boundary targets after simultaneous pinning."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1777_simultaneous_multi_pin_lift import main as previous
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1769_independent_full_six_factor_pencils import modout
def main():
 S,I,E,V=frame()
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 R=json.loads(Path('FMM-A1777-simultaneous-multi-pin-lift-result.json').read_text())[0]['cases']
 W=[[list(pivots(S[i][h]for i in J).values())for h in range(3)]for J in grp]
 out=[]
 for X in R:
    if X['winner']:continue
    a,b=X['I'];B=X['noncoloop'];h=B.index(3)
    p,q=S[a][h],S[b][h]
    _,K=dependencies([*sum([U[h]for U in W],[]),p,q]);assert len(K)==1
    k=K[0];cores=[len(U[h])for U in W];n=sum(cores)
    assert k.get(n) and k.get(n+1)
    z=[any(x in k for x in range(sum(cores[:j]),sum(cores[:j+1]))) for j in range(3)]
    A0={};m.add(A0,p,k[n]);m.add(A0,q,k[n+1]);assert A0
    Q0=[pivots([A0])if j==h else {}for j in range(3)]
    F=[[[residue(S[i][d],Q0[d])for d in range(3)]for i in J]for J in grp]
    H0=[]
    for j in range(3):
       d=[len(pivots(A[d0]for A in F[j]))for d0 in range(3)]
       Y,dd=compact(tensor([A for A in F[j] if all(A)]))
       ks=[koszul(Y,dd,k,1)for k in range(3)]
       cc=commutator(Y,dd,10)
       H0.append([d,ks,cc])
    R0=tensor([A for J in F for A in J if all(A)])
    R0,D=compact(R0);bounds=[]
    for j in range(3):
       bounds.append(koszul(R0,D,j,1))
    print((a,b),'kill',h,'support',z,'dims',D,'per block',H0,flush=True)
    out.append(dict(I=[a,b],projected_axis=h,lost=np(A0),component_support=z,marginal_after_projection=H0,whole_shape=D,whole_koszul=bounds))
 with Path('FMM-A1779-projected-lost-components-exact-rank-result.json').open('x')as file:json.dump(out,file,indent=2)
def np(A):return [[j,str(z)]for j,z in sorted(A.items())]
if __name__=='__main__':main()
