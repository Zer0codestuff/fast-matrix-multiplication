"""Independent exact two-mask survivor replay for the d7 E35 dual incident band."""
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import json,time,hashlib,gzip
from sympy import Matrix
from audit_B_E35_strong_row_band_layout import D,B,read

def transform(V,L,R,Z):
 Q0=defaultdict(F)
 for (i,j),v in V.items():
  for a in range(L.rows):
   x=L[a,i]
   if not x:continue
   for b in range(R.cols):
    y=R[j,b]
    if y and (a,b) not in Z:Q0[a,b]+=F(str(x*y))*v
 return bool(any(Q0.values()))
if __name__=='__main__':
 t=time.time();p=B/'15x14x14_m1645_Q_B-dual-incident-band-14-A0-7-C0-7-certificate.json';J=json.loads(p.read_text());Q,T,sha=read(B/J['source']);L=Matrix(J['L']);P=Matrix(J['in_axis_basis']);R=Matrix(J['out_axis_basis']);assert all(abs(x.det())==1 for x in (L,P,R));W=tuple(J['axis_perm_to_source']);assert W==(2,0,1)
 LA=L.T;PA=P.inv().T;RC=R.inv();LC=L.inv().T;Za={(J['row'],j)for j in J['A_absent_columns']};Zc={(j,J['row'])for j in J['C_absent_columns']};A0=[];C0=[]
 for i,(w,U)in enumerate(T):
  if not transform(U[2],LA,PA,Za):A0.append(i)
  if not transform(U[1],RC,LC,Zc):C0.append(i)
 assert set(A0)==set(J['input_terms']) and set(C0)==set(J['output_terms']);assert not set(A0)&set(C0)
 assert set(A0)|set(C0)==set(J['omitted_source_terms']) and len(T)-len(A0)-len(C0)==1645
 S=dict(shape=J['shape'],rank=J['rank'],input_loss=len(A0),output_loss=len(C0),intersection=0,raw_source_sha=sha,exact_basis_dets=[str(k.det())for k in (L,P,R)],source_rows=len(T),mask_validation='independent exact simultaneous transformed raw supports; distinct source factors by cyclic trace leg mapping',seconds=time.time()-t)
 (D/'audit_B_E35_dual_incident_layout_result.json').write_text(json.dumps(S,indent=2)+'\n');print(S,flush=True)
