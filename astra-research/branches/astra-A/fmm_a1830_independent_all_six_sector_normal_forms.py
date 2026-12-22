"""Rebuild all six chart tensors and compare to their two rational normal forms."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,json
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1823_affine_near_block_koszul_robustness import decode
def src(X,S):
 I=X['near'];axis=X['axes'];aa,b=[decode(X[x])for x in ('a','near_b')]
 I0=(I[:5] if not residue(aa,pivots(S[i][axis[0]]for i in I[:5]))else I[5:])
 P=[list(pivots(S[i][h]for i in I0).values())for h in axis];PB=list(pivots(S[i][axis[2]]for i in I).values())
 F=[[coordinate_target(P[j],S[i][h])for j,h in enumerate(axis)]for i in I0]
 A=coordinate_target(P[0],aa);B=coordinate_target(P[1],b)
 assert set(A)=={1} and set(B)=={0} and A[1]*B[0] in (-1,1)
 return tensor(F),A[1]*B[0],I0
def normal_form(A,B):
 d=[4,3,4];perm=[list(it.permutations(range(k)))for k in d]
 for P in it.product(*perm):
    F={tuple(P[h][i]for h,i in enumerate(X)):v for X,v in A.items()}
    if F.keys()!=B.keys():continue
    if not all(abs(v)==abs(B[T])for T,v in F.items()):continue
    for S in it.product((1,-1),repeat=sum(d)):
       code=[[S[sum(d[:h])+i]for i in range(d[h])]for h in range(3)]
       if P[0][1]!=1 or P[1][0]!=0:continue
       if all(v*code[0][i]*code[1][j]*code[2][k]==B[i,j,k]for (i,j,k),v in F.items()):
          return P,code
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 A=[src(X,S)for X in E]
 for j,X in enumerate(E):
    V,a,I=A[j];B,b,I0=A[0 if j<3 else 3]
    M=normal_form(V,B)
    assert M is not None
    P,s=M
    assert P[0][1]==1 and P[1][0]==0 and a in (-1,1)
    print(X['exterior'],'chart',I,'normal',M,'port_scale',a*s[0][1]*s[1][0],flush=True)
    R.append(dict(E=X['exterior'],chart=I,base=I0,permutations=P,signs=s,port_scale=str(a*s[0][1]*s[1][0])))
 with Path('FMM-A1830-independent-all-six-sector-normal-forms-verified.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
