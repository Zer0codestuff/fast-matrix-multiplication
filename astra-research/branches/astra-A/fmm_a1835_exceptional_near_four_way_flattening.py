"""Reinterpret C as 2×2 using the forced C-factor quadric; count off-quadric structure."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get
from fmm_a1834_exceptional_near_c_factor_forced_rank_drop_loci import compactAB
from fmm_a1823_affine_near_block_koszul_robustness import rr
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def normal(T,side):
 # Q = det [[c0,c2],[c3,c1+c3]].
 # First type exceptional line {[[u,u],[v,0]]}; basis right vectors
 # e0+e1,e0 converts this to the diagonal secant. Second type line
 # {[[u,0],[0,v]]} is already diagonal.
 C=[sp.Matrix([[1,0],[0,0]]),sp.Matrix([[0,0],[0,1]]),
    sp.Matrix([[0,1],[0,0]]),sp.Matrix([[0,0],[1,1]])]
 if side:
    P=sp.Matrix([[1,1],[1,0]]).inv()
    C=[K*P for K in C]
 return C
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for j in (0,3):
    A=E[j];U,V=get(A,S);T,a,b=compactAB(U+V);assert (a,b)==(7,6)
    C=normal(T,j==0);W=[[[0]*b for u in range(a)]for _ in range(4)]
    for (i,k,h),z in T.items():
       for p,q in it.product(range(2),repeat=2):
          W[2*p+q][i][k]+=z*C[h][p,q]
    B=[sp.Matrix(M)for M in W]
    F=B[0].row_join(B[1]).col_join(B[2].row_join(B[3]))
    H=sp.Matrix.hstack(*F.T.nullspace()).T
    X=H[:,:a].col_join(H[:,a:]);n=a-X.rank()
    print(A['exterior'],'block ranks',list(map(rr,B)),'full',rr(F),'offdiag stacked',rr(B[1].row_join(B[2])),rr(B[1].col_join(B[2])),'diag allowable a',n,flush=True)
    VF=[]
    for p,q in it.product(range(2),repeat=2):
       G=B[p*2+q]
       VF.append([[str(z)for z in R0]for R0 in G.tolist()])
    R.append(dict(E=A['exterior'],rank_blocks=list(map(rr,B)),rank_total=rr(F),offdiag_stack=[rr(B[1].row_join(B[2])),rr(B[1].col_join(B[2]))],allowed_diag_a=n,new=VF,left_kernel=[[str(z)for z in U]for U in H.tolist()]))
 with Path('FMM-A1835-exceptional-near-four-way-flattening-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
