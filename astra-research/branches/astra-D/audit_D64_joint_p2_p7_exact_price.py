"""Exact joint p2-positive-width/G L2 and p7 labeled cutoff G L7 at uniform p4, target search."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
import json,sys,time
from sympy import Matrix,eye
import numpy as np
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
from audit_D57_common_group_missing_axis_two_shears import exact
from audit_D57_common_group_threshold_flags import annih
from audit_D38_multilevel_outer_flags import flags,witness as qwit
from audit_D42_smith_flag_lattices import saturated_span,units,witness
from audit_E_F03_common_factor import profile
O=[tuple(Matrix(Q[j],Q[(j+1)%3],lambda a,b: U[j].get((a,b),0))for j in range(3))for U in A]
G0,_=flags(O,0,(1,));G1=[]
for m,G in G0:
 H=Matrix(G);assert H.det();T=tuple(int(not (m[0]>>i&1 and m[0]>>j&1))for i,j in groups);G1.append((T,G))
print('p2 complete Q masks',len(G0),'all directly Z?',all(abs(Matrix(G).det())==1 and all(v.q==1 for v in Matrix(G))for _,G in G1),flush=True)
N=96;K=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)];P=dict(zip(K,map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))
B0=P.copy();B1=json.loads((D/'audit_D62_price_strong_p7_flags_result.json').read_text())
for j in B1['results']:
 if j['ring']=='Q':
  for z in j['cases']:
   k=tuple(z['shape']);B0[k]=min(B0[k],z['rank'])
shape=lambda d:tuple(sorted(d))


def Cw(r,J):
 Q0=json.loads((D/f'audit_D61_r{r}_span_checkpoint.json').read_text());K={}
 for k in ('left','right'):
  K[k]=[(int(m),tuple(tuple(F(z)for z in row)for row in X))for m,R in Q0[k]for X in R]
 m0,L=K['left'][J['left_index']];m1,R=K['right'][J['right_index']];assert m0|m1==J['raw_mask'];X=annih(L);Y=annih(R)
 Sx,Sy=saturated_span(X),saturated_span(Y);z=units(Sx.T*Sy,())
 if z>=r:return 'Z',witness(((0,0),),[Sx],[Sy],(r,),7,())
 return 'Q',qwit(((0,0),),[X],[Y],(r,),7)


def run(cases):
 R=[];cache={};t0=time.time()
 for a0,b0,c0 in cases:
  assert b0%4==0;assert a0<=N and b0<=N and c0<=N
  b=b0//4;n=c0//7;r=c0%7;prior=B0[shape((a0,b0,c0))]
  if r not in cache:
   J=json.loads((D/f'audit_D63_p7_labeled_atlas-r{r}_result.json').read_text())['profiles'];H=np.array([z['profile']for z in J],dtype=np.int64);cache[r]=(H,J)
  H,J=cache[r];best=(1<<40,None,None,None);candidates=0
  stable=1<<40
  if a0%2==0:
   L=np.array([P[shape((a0//2,b,2*n+i))]for i in range(3)],dtype=np.int64);stable=int(L[H].sum(axis=1).min())
  for small in range(1,a0//2+1):
   big=a0-small
   for T,G in G1:
    L=np.array([[P[shape((big if j else small,b,2*n+i))]for i in range(3)]for j in T],dtype=np.int64)
    W=L[np.arange(23)[None,:],H].sum(axis=1);x=int(W.argmin());k=int(W[x]);candidates+=len(W)
    if k<best[0]:best=k,(small,big),G,J[x]
  c,(lo,hi),G,j=best;ring,C=Cw(r,j);G=[Matrix(G),eye(4),C];I=[x.inv()for x in G];T=[]
  for X in O:
    Z=[I[j]*X[j]*G[(j+1)%3]for j in range(3)];T.append(tuple({(a,b):F(str(S[a,b]))for a,b in product(range(S.rows),range(S.cols))if S[a,b]}for S in Z))
  W=[[hi,lo],[b]*4,[n+int(i<r)for i in range(7)]];K=profile(T,W);L0=Counter((max(K[i][0],K[j][0]),b,K[i][2]+K[j][2])for i,j in groups);c0x=sum(P[shape(g)]*v for g,v in L0.items());assert c==c0x
  Z=dict(shape=shape((a0,b0,c0)),orientation=(a0,b0,c0),prior=prior,rank=c,p2_literal_uniform=stable,outer_exact=exact(T),active_joint_options=candidates,partitions=W,gauges=[[[str(v)for v in z]for z in g.tolist()]for g in G],det=[str(g.det())for g in G],missing_axis_ring=ring,leaf_histogram=[(k,v,P[shape(k)])for k,v in sorted(L0.items())]);R.append(Z);print(Z,flush=True)
 (D/'audit_D64_joint_p2_p7_exact_price_result.json').write_text(json.dumps(dict(ranks=R,elapsed=time.time()-t0,scope='complete Q p2 one cutoff and all positive widths, arbitrary GL7(Q) labeled single cutoff profile atlas, fixed p4 uniform, same pinned cap96 F12S homogeneous+F05 price table'),indent=2)+'\n')
if __name__=='__main__':run([tuple(map(int,s.split(',')))for s in sys.argv[1:]])
