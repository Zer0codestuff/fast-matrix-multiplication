"""Look for exact saturated Koszul certificate at exceptional near projection."""
from pathlib import Path
import itertools as it,json
from fractions import Fraction as Q
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import arrange,decode,rr
from fmm_a1825_near_affine_plane_rank_nine_orbit import absc
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1831_saturated_koszul_image_pairspace import image_constraints
from fmm_a1245_portal_jet_rank_cleanup import tensor
def get(X,S):
 I=X['near'];axis=X['axes'];aa,b=[decode(X[x])for x in ('a','near_b')]
 P=[]
 for h in range(3):
    init=[aa,b][h]if h<2 else None
    U=list(pivots(S[i][axis[h]]for i in I).values());D=[init]if init else []
    for W in U:
       if residue(W,pivots(D)):D.append(W)
    assert len(D)==len(U);P.append(D)
 F=[[coordinate_target(P[h],S[i][axis[h]])for h in range(3)]for i in I]
 z=absc(X,0,(0 if X['exterior'][0]<9 else (-1 if X['exterior'][0]==10 else 1)))
 active0=(0 if not residue(aa,pivots(S[i][axis[0]]for i in I[:5]))else 1)
 F0=F[:5];F1=F[5:]
 if active0:F1.append([{0:Q(1)},{0:Q(1)},dict(enumerate(z))])
 else:F0.append([{0:Q(1)},{0:Q(1)},dict(enumerate(z))])
 return F0,F1
def transform(F,k,d,h=2):
 # quotient by k in the selected mode then choose actual remaining coordinate rows.
 x=next(j for j,v in enumerate(k)if v)
 def f(U):
    X={i:u for i,u in U.items()if i!=x};s=Q(U.get(x,Q(0)))/k[x]
    return {(i if i<x else i-1):z for i in range(d)if i!=x and (z:=X.get(i,0)-s*k[i])}
 return [[f(U)if d==h else U for d,U in enumerate(V)]for V in F]
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for A in E:
    U,V=get(A,S);O=[]
    for k in it.product((-1,0,1),repeat=4):
       if next((v for v in k if v),0)!=1:continue
       F0=transform(U,k,4);F1=transform(V,k,4)
       F=[W for W in F0+F1 if all(W)]
       M,d=arrange(F,2);r=rr(M)
       if r>=18:
          H=image_constraints(M,d)
          box=[j for j in range(len(d))];l=d[0]*d[2]-rr(H)
       else:l=None
       O.append(dict(k=k,rank=r,pairspan=l))
    print(A['exterior'],'projected max',max(q['rank']for q in O),'best',[q for q in O if q['rank']>=18],flush=True)
    R.append(dict(E=A['exterior'],cases=O))
 with Path('FMM-A1833-exceptional-near-pencil-wedge-restrictions-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
