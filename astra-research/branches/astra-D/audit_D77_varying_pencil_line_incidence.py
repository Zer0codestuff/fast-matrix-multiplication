"""Finite family intersection closure along genuinely varying generic rank-one p7 pencils."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
import json,sys,time
from flint import fmpq
from audit_D74_F37_isolated_pencil_parameters import menu
D=Path(__file__).parent;E=D.parent/'astra-E';sys.path.insert(0,str(E))
from F33_p7_pencil_atlas import source,spaces,canon,mat,annih

def first_line(h,N,Q,clf):
 M=[Z[2].transpose()if h=='left'else Z[1]for Z in N];R={}
 for i in [Z['group']for Z in clf if Z['side']==h and Z['rank_bound']==1 and Z['generic_pencil']]:
  a,b=Q[i];A=canon(M[a],2);B=canon(M[b],2)
  assert len(A)==len(B)==1
  X=canon(mat(A+B),2)
  if len(X)==2:R.setdefault(X,[]).append(i)
 return R

def intersection(T,Y):
 Z=mat(T)*Y;found=None
 for k in range(Z.ncols()):
  a,b=Z[0,k],Z[1,k]
  if not(a or b):continue
  if found is None:found=a,b
  else:
   x,y=found
   if a*y!=b*x:return None
 if found is None:return () # full continuum intersects this carrier, not an isolated ray
 x,y=found;V=tuple(y*a-x*b for a,b in zip(*T,strict=True));assert any(V)
 return canon(mat((V,)),1)

if __name__=='__main__':
 t=time.time();dim,src,N,Q,W,_=source();J=json.loads((D/'audit_D75_r5_mixed_enriched_checkpoint.json').read_text());K=json.loads((D/'audit_D74_F37_isolated_pencil_parameters_result.json').read_text())['pencils'];O=[];J0={**J}
 for h in ('left','right'):
  L,ann,X,B,C=spaces(J,h,N,Q,W,2,2);R=set(L);F0=first_line(h,N,Q,K);G={};nodes=0;plane=0;tests=0
  for P,Q0 in F0.items():
   for i,Y in enumerate(ann):
    z=intersection(P,Y);tests+=1
    if z is None:continue
    if not z:plane+=1;continue
    nodes+=1
    if z not in R:G.setdefault(z,dict(family_pairs=Q0,carrier=i,source_carrier=[[str(v)for v in row]for row in L[i]]))
  pool1=[r for r in R if len(r)==1];F1=dict(G)
  for L0,E0 in G.items():
   for U in pool1+list(G):
    V=canon(mat(L0+U),2)
    if V and V not in R and V not in F1:F1[V]=dict(left_ray=[[str(v)for v in l]for l in L0],right_ray=[[str(v)for v in l]for l in U])
  J0[h]=J[h]+[[0,[[[str(v)for v in u]for u in V]for V in F1]]]
  O.append(dict(side=h,base_carriers=len(R),varying_generic_rank1_families=[dict(pairs=j,span=[[str(v)for v in row]for row in Z])for Z,j in F0.items()],tested_intersections=tests,isolated_occurrences=nodes,full_plane_occurrences=plane,additional_rank1=len(G),additional_rank2=len(F1)-len(G),new_carriers=[dict(space=[[str(v)for v in row]for row in V],reason=x)for V,x in F1.items()]));print({k:v if k!='new_carriers'else v[:2]for k,v in O[-1].items()},flush=True)
 (D/'audit_D77_varying_pencil_line_incidence_result.json').write_text(json.dumps(dict(source=src,scope='one finite generation of isolated intersections of every varying generic rank-one pencil family with all step2 + D75 carriers; add resulting rays and their rank2 sums with all existing reachable rays; not closure of continuous families',cases=O,elapsed=time.time()-t),indent=2)+'\n')
 (D/'audit_D77_r5_varying_line_enriched_checkpoint.json').write_text(json.dumps(J0,separators=(',',':'))+'\n')
