#!/usr/bin/env python3
"""Check exterior rank-profile and incidence deviations in the unrestricted exact second-order jets."""
from pathlib import Path
import numpy as np,json
from itertools import combinations,product
from verify_D873_DPS48_full_tangent import raw

def main():
 P=json.loads(Path('verify-D873-DPS48-full-tangent.json').read_bytes())
 E=json.loads(Path('verify-D875-DPS48-full-exact-second-order.json').read_bytes())
 d=int(E['second_order_common_denominator'])
 T,ds,_=raw();T=T.reshape(48,3,4,4).astype(object)
 X=[]
 for arr in (P['tangent_basis'],E['second_order_coeffs']):
  U=np.zeros((len(arr),2304),object)
  for m,L in enumerate(arr):
   for j,v in L:U[m,j]=int(v)
  X.append(U.reshape(len(U),48,3,4,4))
 U,V=X;M=E['exact_second_order_monomials']
 E0=[];E1=[];E2=[]
 for i,a,s,t in product(range(32),range(3),combinations(range(4),2),combinations(range(4),2)):
  j,k=s;l,m=t
  B=T[i,a];A=U[:,i,a];C=V[:,i,a]
  for h,(u,v) in enumerate(M):
   q=0
   for x,y,z,w,c in [(j,l,k,m,1),(j,m,k,l,-1)]:
    q+=c*(B[x,y]*C[h,z,w]+C[h,x,y]*B[z,w]+d*(A[u,x,y]*A[v,z,w]+(A[v,x,y]*A[u,z,w]if u!=v else 0)))
   if q:E0.append([i,a,s,t,h,int(q)])
 for a,i,j in product(range(3),range(32),range(32)):
  b=(a-1)%3
  B=T[i,b];C=T[j,a]
  if any((B@C).flat):continue
  for k in range(10):
   G=U[k,i,b]@C+B@U[k,j,a]
   if any(G.flat):E1.append([a,i,j,k,list(map(int,G.flat))])
  for k,(u,v) in enumerate(M):
   G=V[k,i,b]@C+B@V[k,j,a]+d*(U[u,i,b]@U[v,j,a]+(U[v,i,b]@U[u,j,a]if u!=v else 0))
   if any(G.flat):E2.append([a,i,j,k,list(map(int,G.flat))])
 O=dict(rank_one_quadratic_failures=len(E0),first_rank_witnesses=E0[:10],incidence_linear_failures=len(E1),first_linear_incidence_witnesses=E1[:10],
     incidence_quadratic_failures=len(E2),first_quadratic_incidence_witnesses=E2[:10])
 f=Path('verify-D1015-DPS48-full-germ-exterior-quadratic.json');f.write_text(json.dumps(O,indent=2)+'\n')
 print(O,flush=True)
if __name__=='__main__':main()
