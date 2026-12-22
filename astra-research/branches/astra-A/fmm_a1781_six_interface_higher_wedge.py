"""Find the exact first candidate after sharing two exterior directions."""
from pathlib import Path
import collections as co,itertools as it,json
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1747_small_core_pin_routes import cv,sets
from fmm_a1738_new_10cubed_two_flag_clean_pins import apply,mat
from fmm_a1769_independent_full_six_factor_pencils import modout
def main():
 S,I,E,V=frame()
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 R=json.loads(Path('FMM-A1778-six-exterior-pairs-projection-geometry-result.json').read_text())
 O=[]
 for X in R:
    a=X['component_support'].index(True);J=[*grp[a],*X['I']]
    G=[J]+[Y for w,Y in enumerate(grp)if w!=a]
    d=[[len(pivots(S[i][h]for i in W))for h in range(3)]for W in G]
    tot=[len(pivots(S[i][h]for W in G for i in W))for h in range(3)]
    pure=[sum(w[h]for w in d)==tot[h]for h in range(3)]
    N,dd=compact(tensor([S[i]for i in J]))
    C=commutator(N,dd,12);K=[(h,j,koszul(N,dd,h,j))for h in range(3)for j in range(1,1+dd[h]//2)]
    print(X['I'],'direct',pure,dd,'comm',C,'wedge',K,flush=True)
    O.append(dict(I=X['I'],full_I=J,component=a,d=d,total=tot,direct=pure,shape=dd,commutator=C,koszul=K))
 with Path('FMM-A1781-six-interface-higher-wedge-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
