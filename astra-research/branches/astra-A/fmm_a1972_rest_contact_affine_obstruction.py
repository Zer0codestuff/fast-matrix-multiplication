"""A1972. Direct affine rest-bank rank-ten test; done before costly
7×6×4 geometry of the weaker pin quotient."""
from pathlib import Path
import json
import sympy as sp
from fmm_a1971_rest_paired_contact_projective import instances
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1823_affine_near_block_koszul_robustness import arrange
from fmm_a1824_affine_near_block_koszul_rank_drop_ideal import residual,minors
from fmm_a1961_isolated_nine_independent_replay import equations
def main():
 S,I,E,V=frame()
 Z=json.load(open('FMM-A1969-protected-nonzero-lift-frontier-result.json'))
 H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 R=[]
 for x,(J,r,u,v,_)in zip(Z,instances()):
  c=x['axis'];a=(c+1)%3;b=(c+2)%3;order=(a,b,c)
  F=[[S[i][h]for h in order]for i in grp[r]]
  B=[]
  for h,old in enumerate([u,v,None]):
   D=[old]if old else []
   for z in pivots(x[h]for x in F).values():
    if residue(z,pivots(D)):D.append(z)
   B.append(D)
  G=[[coordinate_target(B[h],z)for h,z in enumerate(x)]for x in F]
  assert [len(z)for z in B]==[8,6,4]
  t=sp.symbols('v:4');Y=G+[[{0:1},{0:1},dict(enumerate(t))]]
  U,d=arrange(Y,2)
  r0,V=residual(U);assert r0>=24
  E=minors(V,28-r0,t) if r0<28 else [sp.Integer(1)]
  Q=sp.groebner(E,*t)
  # Also test the best ordinary flattening and all degree-one Koszul maps
  # after the proved shared-axis rank condition. Skip expensive large minor
  # families; this is a bounded exact pilot, no solution inferred from them.
  print(J,'base',r0,'d',V.shape,'ideal',list(Q),flush=True)
  W=[]
  for h in (0,1):
   U0,ds=arrange(Y,h)
   if min(U0.rows,U0.cols)<=9*(ds[0]-1):continue
   U1=U0.applyfunc(lambda z:Q.reduce(z)[1])
   E0,P0=equations(U1,9*(ds[0]-1))
   Q0=sp.groebner([*E,*E0],*t)
   print(J,'axis',h,'pivots',len(P0),'ideal',list(Q0),flush=True)
   W.append(dict(axis=h,pivots=P0,ideal=list(map(str,Q0))))
  R.append(dict(I=J,base=r0,shape=V.shape,ideal=list(map(str,Q)),more=W))
 with Path('FMM-A1972-rest-contact-affine-obstruction-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
