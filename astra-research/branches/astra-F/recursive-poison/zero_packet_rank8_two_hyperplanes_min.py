#!/usr/bin/env python3
"""Numerical candidate finder, exact witness parity replay, CP8 no-full narrow family."""
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
import json,sys
from zero_packet_cp7_full_bank import bits,xor,ip,rep
from zero_packet_cp8_intrinsic_legal import legal
P=Path(__file__).parent
records=[]
for s in (P/'zero_packet_rank8_two_hyperplanes_result.log').read_text().splitlines():
 if not s.startswith('chart '):continue
 d,p,q,g,*B=map(int,s.split()[1:]);assert len(B)==d
 records.append((g,d,p,q,B))
seen=set();found=[];best=27;j=0
for g,d,p,q,B in sorted(records):
 kk=(tuple(B),min(p,q),max(p,q))
 if kk in seen:continue
 seen.add(kk);j+=1
 if len(sys.argv)>1 and j>int(sys.argv[1]):break
 VA=rep(x for x in range(256) if not ip(x,p));VC=rep(x for x in range(256) if not ip(x,q))
 V=[VA,B,VC];T=list(legal(V));assert len(T)==g
 n=len(T); r=49*d;k=r+1
 F=lil_matrix((k+1,n+k));cnt=np.zeros(k)
 for i,(v,h,_) in enumerate(T):
  for z in bits(v|(h<<r)):F[z,i]=1;cnt[z]+=1
  F[k,i]=1
 for z in range(k):F[z,n+z]=-2
 lo=np.zeros(k+1);lo[r]=1;hi=lo.copy();hi[-1]=best-1
 opt=milp(c=np.concatenate((np.ones(n),np.zeros(k))),integrality=np.ones(n+k),
          bounds=Bounds(0,np.concatenate((np.ones(n),np.floor(cnt/2)))),
          constraints=LinearConstraint(F.tocsr(),lo,hi),options={'time_limit':4})
 A=[] if opt.x is None else [z for z in range(n) if opt.x[z]>.5]
 if A:
  assert xor(T[z][0] for z in A)==0 and xor(T[z][1] for z in A)==1 and len(A)<best
  best=len(A)
  found.append(dict(V=V,p=p,q=q,length=len(A),terms=[T[z][2] for z in A],legal=g))
  (P/'zero_packet_rank8_two_hyperplanes_shorter.json').write_text(json.dumps(found,indent=2)+'\n')
 print(j,p,q,B,'legal',g,'status',opt.status,'length',len(A) if A else None,flush=True)
