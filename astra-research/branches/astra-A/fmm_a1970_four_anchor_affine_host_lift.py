"""A1970. Any paired bank lift in these six seeds requires rank nine
of D + a fixed pair times a varying shared third factor."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1955_four_anchor_quotient_pressure import combine
from fmm_a1823_affine_near_block_koszul_robustness import arrange,decode,rr
from fmm_a1824_affine_near_block_koszul_rank_drop_ideal import residual,minors

def data():
 S,I,E,V=frame()
 hits=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3)for i in hits[j]]for d in range(3)]
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 Z=json.load(open('FMM-A1969-protected-nonzero-lift-frontier-result.json'))
 W={tuple(x['I']):x for x in json.load(open('FMM-A1966-four-anchor-single-lost-rigidity-result.json'))['results']}
 for x in Z:
  J=x['I'];assert x['masks']==[[3,1]] and x['protected']==[1,3]
  c=x['axis'];k=x['host'];a,b=(c+1)%3,(c+2)%3
  o=next(y for y in W[tuple(J)]['near']if y['C']==c)
  cut=decode(o['w'])
  # Second factor of both protected dyads lies in mode b and the unique
  # surviving interface mask has killed the unprotected slot at index 2 there.
  B=[S[i][b]for i in J]
  _,K=dependencies([residue(u,P[b])for u in B])
  L=next(q for q in K if set(q)=={1,2})
  assert L[1];b0={i:q/L[1]for i,q in combine(B,L).items()}
  assert b0 and not residue(b0,pivots(S[i][b]for i in grp[k]))
  # Wedge the 4D shared mode a, with fixed first two rays in b,c.
  order=(b,c,a);F=[[S[i][h]for h in order]for i in grp[k]]
  basis=[]
  for h,old in enumerate([b0,cut,None]):
   D=[old]if old else []
   for v in pivots(x[h]for x in F).values():
    if residue(v,pivots(D)):D.append(v)
   basis.append(D)
  G=[[coordinate_target(basis[h],v)for h,v in enumerate(f)]for f in F]
  assert [len(v)for v in basis]==[8,6,4]
  yield J,b0,cut,G,basis

def main():
 R=[]
 for J,b0,cut,G,B in data():
  t=sp.symbols('v:4');X=G+[[{0:1},{0:1},dict(enumerate(t))]]
  U,d=arrange(X,2);r,V=residual(U);assert r>=24
  E=minors(V,28-r,t)if r<28 else [sp.Integer(1)]
  Q=sp.groebner(E,*t)
  print(J,'shape',V.shape,'baseline',r,'minors',len(E),'Gb',list(Q),flush=True)
  R.append(dict(I=J,base=r,residual_shape=V.shape,coeff_count=len(E),ideal=list(map(str,Q)),
                pair=[[[i,str(z)]for i,z in sorted(w.items())]for w in (b0,cut)],residual=[[str(z)for z in row]for row in V.tolist()]))
 with Path('FMM-A1970-four-anchor-affine-host-lift-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
