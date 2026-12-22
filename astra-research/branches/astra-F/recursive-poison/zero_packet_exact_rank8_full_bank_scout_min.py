#!/usr/bin/env python3
"""Find, but do not claim absent, packet lengths below 28 in positive CP-eight charts."""
from pathlib import Path
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix
import json
from zero_packet_cp8_affine_code_explore import leg
from zero_packet_cp7_full_bank import bits,xor
P=Path(__file__).parent
records=[]
for s in (P/'zero_packet_exact_rank8_full_bank_result.log').read_text().splitlines():
 if not s.startswith('chart '):continue
 d,e,g,*M=map(int,s.split()[1:]);assert len(M)==d+e
 records.append((g,d,e,M[:d],M[d:]))
records.sort()
assert len(records)==102
found=[]
for rank,(g,d,e,B,C) in enumerate(records):
 A=list(leg(B,C));assert len(A)==g
 n=len(A); r=8*d*e;q=r+1
 F=lil_matrix((q+1,n+q)); ct=np.zeros(q)
 for j,(v,h,_) in enumerate(A):
  for i in bits(v|(h<<r)): F[i,j]=1;ct[i]+=1
  F[q,j]=1
 for i in range(q):F[i,n+i]=-2
 lo=np.zeros(q+1);lo[-2]=1;hi=lo.copy();hi[-1]=27
 opt=milp(c=np.concatenate((np.ones(n),np.zeros(q))),integrality=np.ones(n+q),
          bounds=Bounds(0,np.concatenate((np.ones(n),np.floor(ct/2)))),
          constraints=LinearConstraint(F.tocsr(),lo,hi),options={'time_limit':6})
 T=[] if opt.x is None else [j for j in range(n) if opt.x[j]>.5]
 if T:
  assert xor(A[j][0] for j in T)==0 and xor(A[j][1] for j in T)==1 and len(T)<28
 res=dict(i=rank,B=B,C=C,g=g,status=int(opt.status),found_length=len(T) if T else None,terms=[A[j][2] for j in T])
 print(json.dumps({k:v for k,v in res.items() if k!='terms'}),flush=True)
 if T:
  found.append(res)
  (P/'zero_packet_smaller_cp8_full_witness.json').write_text(json.dumps(found,indent=2)+'\n')
