"""When quotient by a proposed B factor reaches 8×4, check saturated pair space."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get,transform
from fmm_a1823_affine_near_block_koszul_robustness import arrange,rr
from fmm_a1831_saturated_koszul_image_pairspace import image_constraints
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def to_terms(T,d):
 # Exact expansion in ordinary simple coordinate terms; all later calculations linear.
 return [[{i:Q(1)},{j:Q(1)},{k:q}]for (i,j,k),q in T.items()]
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for j in (0,3):
    A=E[j];U,V=get(A,S);T,d=compact(tensor([W for W in U+V if all(W)]));Z=to_terms(T,d)
    C=co.Counter();P=[]
    for b in it.product((0,1,-1),repeat=6):
       if next((x for x in b if x),0)!=1:continue
       F=[U for U in transform(Z,b,6,h=1)if all(U)]
       M,d0=arrange(F,1,True);r=rr(M)
       if r<32:C[(r,0)]+=1;continue
       H=image_constraints(M,d0);q=d0[0]*d0[2]-rr(H);C[(r,q)]+=1
       if q>=8:P.append(b)
    print(A['exterior'],'quotient rank/allowed pair span',dict(C),'not_excluded',len(P),flush=True)
    R.append(dict(E=A['exterior'],hist=[[r,q,v]for (r,q),v in sorted(C.items())],not_excluded=P))
 with Path('FMM-A1837-exceptional-near-b-saturation-locus-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
