"""Use equality of nine rank-one Koszul images, not only matrix rank."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import sympy as sp
from flint import fmpq_mat
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import arrange,decode,rr
from fmm_a1825_near_affine_plane_rank_nine_orbit import absc
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def image_constraints(M,d):
 c,a,b=d;I={K:i for i,K in enumerate(it.combinations(range(c),2))}
 W=M.T.nullspace();H=[]
 for N in W:
    for s in range(c):
       R=[0]*(b*c)
       for i in range(c):
          if i==s:continue
          j=I[tuple(sorted((i,s)))];sg=1 if i<s else -1
          for h in range(b):R[h*c+i]=sg*N[j*b+h]
       if any(R):H.append(R)
 return sp.Matrix(H) if H else sp.zeros(0,b*c)
def run():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for A in E:
    I=A['near'];axis=A['axes'];aa,b=[decode(A[x])for x in ('a','near_b')]
    P=[]
    for h in range(3):
       init=[aa,b][h]if h<2 else None
       U=list(pivots(S[i][axis[h]]for i in I).values());D=[init]if init else []
       for W in U:
          if residue(W,pivots(D)):D.append(W)
       assert len(D)==len(U);P.append(D)
    F=[[coordinate_target(P[h],S[i][axis[h]])for h in range(3)]for i in I]
    T=[]
    for u,v in it.product((-1,0,1,2),repeat=2):
       x=absc(A,u,v);X=[*F,[{0:Q(1)},{0:Q(1)},dict(enumerate(x))]]
       M,d=arrange(X,2,False);r=rr(M)
       if r!=27:T.append([u,v,r,None]);continue
       H=image_constraints(M,d);r1=d[0]*d[2]-rr(H)
       T.append([u,v,r,r1])
    print(A['exterior'],T,flush=True)
    R.append(dict(E=A['exterior'],samples=T))
 with Path('FMM-A1831-saturated-koszul-image-pairspace-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':run()
