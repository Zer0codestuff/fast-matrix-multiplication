#!/usr/bin/env python3
"""Try to shrink the found 27-term witnesses after actual intrinsic dual restriction."""
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
import json
from zero_packet_cp7_full_bank import bits,xor,span,ip,rep
P=Path(__file__).parent
records=json.loads((P/'zero_packet_smaller_cp8_full_witness.json').read_text())
def legal(V):
 S=[span(x) for x in V];r=8
 K=[{t for t in range(1<<r) if all(not ip(t,u) for u in W)} for W in V]
 d,e,f=map(len,V)
 def coeff(M):
  P=[0];H=[0]
  for x in M:H+=[h^(p&x) for h,p in zip(H,P)];P+=[p^x for p in P]
  return H
 HA,HB,HC=map(coeff,V)
 for j,y in enumerate(S[1]):
  if not j:continue
  for k,z in enumerate(S[2]):
   if not k or y&z not in K[0]:continue
   v=sum(k<<(f*t) for t in bits(j))
   bc=(HB[j]&z)^(HC[k]&y)
   for i,x in enumerate(S[0]):
    if not i or x&z not in K[1] or x&y not in K[2]:continue
    ev=(x&y&z).bit_count();assert ev%2==0
    yield sum(v<<(e*f*t) for t in bits(i)),(ev//2+ip(x,bc)+ip(HA[i],y&z))%2,(i,j,k)
if __name__=="__main__":
 found=[];seen=set()
 for R in records:
  A=list(1<<j for j in range(8));B=R['B'];C=R['C'];EV=list(map(span,(A,B,C)))
  V=[rep(E[t[leg]] for t in R['terms']) for leg,E in enumerate(EV)]
  shape=list(map(len,V)); original=list(map(len,(A,B,C)))
  if shape==original:continue
  k=tuple(map(tuple,V))
  if k in seen:continue
  seen.add(k)
  E2=list(map(span,V))
  T=[tuple(F.index(E[t[j]]) for j,(E,F) in enumerate(zip(EV,E2))) for t in R['terms']]
  X=list(legal(V));idx={h:(t,q) for t,q,h in X}
  assert xor(idx[h][0] for h in T)==0 and xor(idx[h][1] for h in T)==1
  n=len(X);r=shape[0]*shape[1]*shape[2]
  L=lil_matrix((r+2,n+r+1));cnt=np.zeros(r+1)
  for j,(v,h,_) in enumerate(X):
   for i in bits(v|(h<<r)):L[i,j]=1;cnt[i]+=1
   L[r+1,j]=1
  for i in range(r+1):L[i,n+i]=-2
  lo=np.zeros(r+2);lo[r]=1;hi=lo.copy();hi[-1]=26
  opt=milp(c=np.concatenate((np.ones(n),np.zeros(r+1))),
           integrality=np.ones(n+r+1),bounds=Bounds(0,np.concatenate((np.ones(n),np.floor(cnt/2)))),
           constraints=LinearConstraint(L.tocsr(),lo,hi),options={'time_limit':30})
  Y=[] if opt.x is None else [j for j in range(n) if opt.x[j]>.5]
  if Y:
   assert xor(X[j][0] for j in Y)==0 and xor(X[j][1] for j in Y)==1 and len(Y)<=26
  S=dict(full_chart=R['i'],V=V,shape=shape,legal_atoms=n,status=int(opt.status),found_length=len(Y) if Y else None,
         terms=[X[j][2] for j in Y],induced_27=T)
  print(json.dumps({k:v for k,v in S.items() if k not in ('terms','induced_27')}),flush=True)
  found.append(S)
 (P/'zero_packet_cp8_restricted_min_result.json').write_text(json.dumps(found,indent=2)+'\n')
