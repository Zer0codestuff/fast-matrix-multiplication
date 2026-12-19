"""Independent integer/ternary menu frontiers; exact oblique/coordinate separation.
Run from the lane directory. Budget 319 threshold 435 takes a few seconds.
"""
from pathlib import Path
from itertools import combinations_with_replacement
from math import prod
from fractions import Fraction
import json
import rank_profile as R
import multiset as M
h=Path(__file__).parent;t=(7,7,9)
def exact_rank(M):
 A=[[Fraction(x) for x in r] for r in M];k=0
 for j in range(len(A[0])):
  z=next((i for i in range(k,len(A)) if A[i][j]),None)
  if z is None:continue
  A[k],A[z]=A[z],A[k];p=A[k][j];A[k]=[x/p for x in A[k]]
  for i in range(k+1,len(A)):
   v=A[i][j];A[i]=[x-v*y for x,y in zip(A[i],A[k])]
  k+=1
 return k
# Q-integral matrices: cross-factor reductions use no noninteger shear or inverse.
def ker_rank():
 E=[[int(i==j) for i in range(9)] for j in range(9)];W=[E[:5],E[5:],[ [a+b for a,b in zip(E[i],E[i+5])] for i in range(4)]]; U=[set(range(6)),{0,6},set(range(1,7))];rr=[]
 for x in range(7):
  P=[v for i in range(3) if x in U[i] for v in W[i]];g=[[sum(v[a]*v[b] for v in P) for b in range(9)]for a in range(9)];z=exact_rank(g);rr.append(z)
  if x==6:g[4][4]+=1;assert exact_rank(g)==z+1
 assert rr==[9,9,9,9,9,9,8]
 return sum(rr)*7

def main():
 cat=json.loads((h.parent/'astra-six-composition/catalogues/perminov.json').read_text());qmenu=R.T.copy(); zmenu={};zterm={}
 for q in combinations_with_replacement(range(1,10),3):
  data=cat['x'.join(map(str,q))]['ranks'] if min(q)>1 else {'Z':prod(q),'ZT':prod(q)}
  zmenu[q]=313 if q==t else data['Z'];zterm[q]=313 if q==t else data['ZT'];assert qmenu[q]<=zmenu[q]<=zterm[q]
 R.T=zmenu;out=[]
 for b,ub in [(313,428),(319,435)]:
  tests=M.subsets(t,b,ub);passing=sorted((x,k) for k in tests if (x:=M.mixedcap(t,k)[0])>=ub)
  out.append(dict(budget=b,required=ub,multiset_relaxation=len(tests),mixed_envelope=passing));
 assert out[0]['mixed_envelope']==[];cand=out[1]['mixed_envelope'];assert len(cand)==4 and all(z[0]==435 for z in cand)
 for _,blocks in cand:
  core=[q for q in blocks if q!=(1,1,1)];assert len(core)==3 and sum(map(prod,blocks))==435
  mid=next(i for i in (0,1) if all(q[i]==7 for q in core));other=1-mid
  assert all(q[other]+p[other]>7 for i,q in enumerate(core) for p in core[:i]);assert sum(q[2] for q in core)>9
 assert zterm[(5,6,7)]+zterm[(2,4,7)]+zterm[(4,6,7)]==318;assert zterm[(7,7,8)]==278;v=ker_rank();assert v==434
 print(json.dumps(dict(menu='Perminov Z; lower bounds transfer to ZT by per-entry dominance, and witnesses attain ZT fees',proofs=out,ranks={'313':427,'318':434,'319':435},oblique_witness={'prices':[150,45,123],'third_axis_forms':'first five coordinate vectors; last four; e_i+e_(i+5) for i=0..3','first_axis_sets':[[0,1,2,3,4,5],[0,6],[1,2,3,4,5,6]],'rank_without_singleton':v,'rank_with_singleton':v+1}),indent=2))
if __name__=='__main__':main()
