"""Exact isolated low-rank pencil incidence after quotienting a fixed reachable rank-one carrier."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from sympy import symbols,Poly,QQ
from flint import fmpq_mat,fmpq
import json,sys,time
from audit_D74_F37_isolated_pencil_parameters import classify,menu

D=Path(__file__).parent;E=D.parent/'astra-E';sys.path.insert(0,str(E))
from F33_p7_pencil_atlas import source,canon,mat,annih

if __name__=='__main__':
 t=time.time();dim,src,N,Q,W,_=source();J=json.loads((D/'audit_D61_r5_span_checkpoint.json').read_text());K=json.loads((D/'audit_D74_F37_isolated_pencil_parameters_result.json').read_text());H={h:{z['group']for z in K['pencils']if z['side']==h and z['rank_bound']==2 and z['generic_pencil']}for h in ('left','right')};O=[];J0={**J}
 for h in ('left','right'):
  M=[X[2].transpose()if h=='left'else X[1]for X in N];R={tuple(tuple(fmpq(x)for x in row)for row in X)for m,T in J[h]for X in T};F0=set(R);pn=set()
  for i,j in Q:
   for v in menu:
    Z=canon(M[i]-fmpq(str(v))*M[j],2)
    if Z:pn.add(Z)
  for _ in range(2):
   fresh=set()
   for X in F0:
    if len(X)==2:continue
    for Y in pn:
      Z=canon(mat(X+Y),2)
      if Z is not None and Z not in R:fresh.add(Z)
   R|=fresh;F0=fresh
  A0=[z for z in R if len(z)==1];G0={};V=[];lines=0;n=0;off0=[]
  for a,X in enumerate(sorted(A0,key=lambda z:tuple(map(str,z[0])))):
   Y=annih(X);P=[x*Y for x in M];Y0=[{(i,j):F(str(S[i,j]))for i in range(S.nrows())for j in range(S.ncols())if S[i,j]}for S in P]
   for b,(i,j)in enumerate(Q):
    if b not in H[h]:continue
    gener,ts,ops=classify(Y0[i],Y0[j],P[i].nrows(),P[i].ncols(),1);n+=1
    if gener:lines+=1
    for f in ts:
     Z0=canon(M[i]-fmpq(str(f))*M[j],2);assert Z0 is not None
     Z=canon(mat(X+Z0),2);assert Z is not None
     if f and f not in menu:off0.append((a,b,str(f)))
     if Z not in R and Z not in G0:G0[Z]=(a,b,str(f),[[str(x)for x in row]for row in X])
  J0[h]=J[h]+[[0,[[[str(x)for x in row]for row in X]for X in sorted(G0,key=lambda Y:tuple(tuple(map(str,v))for v in Y))]]]
  O.append(dict(side=h,step2_carriers=len(R),fixed_rank_one_carriers=len(A0),generically_rank_le_2_pairs=len(H[h]),exact_mixed_incidence_cases=n,continuous_rank1_quotients=lines,off_menu_isolated_parameters=off0,new_carriers=len(G0),new_witnesses=[dict(carrier=[[str(x)for x in row]for row in X],data=v)for X,v in G0.items()]));print({k:v if k not in ('new_witnesses','off_menu_isolated_parameters')else (len(v),v[:3])for k,v in O[-1].items()},flush=True)
 (D/'audit_D75_mixed_pencil_incidence_result.json').write_text(json.dumps(dict(source=src,scope='all isolated rational incidences of each generically rank<=2 raw pencil with each reachable finite step2 rank1 carrier; continuum quotient families explicitly not claimed',cases=O,elapsed=time.time()-t),indent=2)+'\n')
 (D/'audit_D75_r5_mixed_enriched_checkpoint.json').write_text(json.dumps(J0,separators=(',',':'))+'\n')
