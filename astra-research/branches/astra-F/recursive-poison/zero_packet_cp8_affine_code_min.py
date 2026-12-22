#!/usr/bin/env python3
"""Find short AG dual witnesses in the exact positive charts; bound is only a solver scout."""
import json,sys
from pathlib import Path
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix
from zero_packet_cp7_full_bank import bits,xor
from zero_packet_cp8_affine_code_explore import leg
Q=Path(__file__).parent
records=json.loads((Q/'zero_packet_cp8_affine_code_explore_result.json').read_text())['profiles']
cap=int(sys.argv[1]) if len(sys.argv)>1 else 28
best=cap;best_j=0
for j,R in enumerate(records):
 A=list(leg(R['B'],R['C']));n=len(A); r=8*len(R['B'])*len(R['C']);g=r+1
 F=lil_matrix((g+1,n+g)); cnt=np.zeros(g)
 for i,(v,h,_) in enumerate(A):
  for k in bits(v|(h<<r)):F[k,i]=1;cnt[k]+=1
  F[g,i]=1
 for k in range(g):F[k,n+k]=-2
 lb=np.zeros(g+1);lb[-2]=1;ub=lb.copy();ub[-1]=best-1;lb[-1]=0
 opt=milp(c=np.concatenate((np.ones(n),np.zeros(g))), integrality=np.ones(n+g),
          bounds=Bounds(0,np.concatenate((np.ones(n),np.floor(cnt/2)))),
          constraints=LinearConstraint(F.tocsr(),lb,ub),
          options={'time_limit':30})
 T=[] if opt.x is None else [i for i in range(n) if opt.x[i]>.5]
 if T:
  assert xor(A[i][0] for i in T)==0 and xor(A[i][1] for i in T)==1
  assert len(T)<best
  best=len(T);best_j=j
 res=dict(B=R['B'],C=R['C'],status=int(opt.status),message=opt.message,certified_length=None if not T else len(T),
          numerical_lower_bound=getattr(opt,'mip_dual_bound',None),terms=[A[i][2] for i in T])
 print(j,json.dumps({k:v for k,v in res.items() if k!='terms'}),flush=True)
 (Q/f'zero_packet_cp8_affine_chart{j}_minfrom{cap}.json').write_text(json.dumps(res,indent=2)+'\n')
print(f'best {best} chart {best_j}',flush=True)
