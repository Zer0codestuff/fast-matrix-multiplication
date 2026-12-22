#!/usr/bin/env python3
"""Optional bounded optimization of the new full-bank dual associated to a Fano line."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix
from zero_packet_cp7_full_bank import legal,bits,xor
P=Path(__file__).parent
rows=json.loads((P/'zero_packet_cp7_full_bank_result.json').read_text())['obstructed']
for seed in rows:
 if len(seed['C'])!=6:continue
 A=list(legal(seed['B'],seed['C']))
 n=len(A); r=7*len(seed['B'])*len(seed['C']);g=r+1
 F=lil_matrix((g,n+g));max_ct=np.zeros(g)
 for j,(v,h,_) in enumerate(A):
  for i in bits(v|(h<<r)): F[i,j]=1;max_ct[i]+=1
 for i in range(g):F[i,n+i]=-2
 b=np.zeros(g);b[-1]=1
 opt=milp(c=np.concatenate((np.ones(n),np.zeros(g))), integrality=np.ones(n+g),
          bounds=Bounds(0,np.concatenate((np.ones(n),np.floor(max_ct/2)))),
          constraints=LinearConstraint(F.tocsr(),b,b),
          options={'time_limit':60})
 T=[] if opt.x is None else [j for j in range(n) if opt.x[j]>.5]
 if len(T):
  assert xor(A[j][0] for j in T)==0 and xor(A[j][1] for j in T)==1
 res=dict(B=seed['B'],C=seed['C'],status=int(opt.status),message=opt.message,certified_length=None if not T else len(T),
          numerical_lower_bound=getattr(opt,'mip_dual_bound',None),terms=[A[j][2] for j in T])
 print(json.dumps({k:v for k,v in res.items() if k!='terms'}),flush=True)
 rel=next(x for x in range(1,128) if all((x&y).bit_count()%2==0 for y in seed['C']))
 f=P/f"zero_packet_cp7_width6_relation{rel}.json"
 f.write_text(json.dumps(res,indent=2)+'\n')
