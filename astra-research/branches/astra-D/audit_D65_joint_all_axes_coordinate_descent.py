"""Alternate exact p4 width/gauge subproblem with exact p2/p7 label subproblem, fixed outer format."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json,sys,time,subprocess
import numpy as np
from sympy import Matrix,eye
from audit_D64_joint_p2_p7_exact_price import O,S,D,shape,profile,P,G1,Cw
from audit_E_F03_common_factor import E
from audit_D57_common_group_missing_axis import Q,groups
from audit_D57_common_group_missing_axis_two_shears import exact

G2=json.loads((E/'F24-GROUPED-P4-FULL-FLAGS.json').read_text())['profiles'];G2=[(z['first'],z['gauge'])for z in G2]
D0=json.loads((D/'audit_D64_joint_p2_p7_exact_price_result.json').read_text())['ranks'];prices=P

def transform(G):
 G=list(map(Matrix,G));I=[x.inv()for x in G];T=[]
 for U in O:
  V=[I[j]*U[j]*G[(j+1)%3]for j in range(3)]
  T.append(tuple({(a,b):F(str(S[a,b]))for a,b in product(range(S.rows),range(S.cols))if S[a,b]}for S in V))
 return T

def group(T,W):
 t=profile(T,W);return [tuple(max(t[i][k],t[j][k])if k<2 else t[i][k]+t[j][k]for k in range(3))for i,j in groups]

def check(G,W,n):
 T=transform(G);S=Counter(group(T,W));v=sum(prices[shape(k)]*w for k,w in S.items());assert v==n
 return dict(rank=n,partitions=W,gauges=G,det=[str(Matrix(g).det())for g in G],outer_exact=exact(T),leaf_histogram=[(k,w,prices[shape(k)])for k,w in sorted(S.items())])

def adjust_b(A0,n):
 G=A0['gauges'];W=A0['partitions'];T=group(transform(G),W)
 C=[[prices[shape((a,w,c))]for w in range(1,n+1)]for a,b,c in T];L=' '.join(map(str,(n,4,23,len(G2),*(k for V in C for k in V),*(m for z,p in G2 for m in z))))+'\n'
 out=subprocess.check_output([str(D/'audit_D43_exact_axis_budget_dp.run')],input=L,text=True);r,j,*w=map(int,out.split());assert r<=A0['rank']
 if r==A0['rank']:return A0
 return check([G[0],G2[j][1],G[2]],[W[0],w,W[2]],r)

def adjust_ac(X,a0,c0):
 n=c0//7;r=c0%7;T=group(transform(X['gauges']),X['partitions']);J=json.loads((D/f'audit_D63_p7_labeled_atlas-r{r}_result.json').read_text())['profiles'];H=np.array([z['profile']for z in J],dtype=np.int64)
 bs=[b for a,b,c in T];B=np.arange(23)[None,:];V=(X['rank'],None,None,None)
 for lo in range(1,a0//2+1):
  hi=a0-lo
  for G,AA in G1:
   K=np.array([[prices[shape((hi if a else lo,b,2*n+i))]for i in range(3)]for a,b in zip(G,bs,strict=True)],dtype=np.int64);S=K[B,H].sum(axis=1);j=int(S.argmin());k=int(S[j]);
   if k<V[0]:V=k,(lo,hi),AA,J[j]
 if V[0]>=X['rank']:return X
 k,(lo,hi),A0,j=V;ring,G=Cw(r,j);C=[list(map(str,g)) for g in G.tolist()]
 return check([A0,X['gauges'][1],C],[[hi,lo],X['partitions'][1],[n+int(i<r)for i in range(7)]],k)


def run(cases):
 O=[];t=time.time()
 for a,b,c in cases:
  z=next(y for y in D0 if y['orientation']==[a,b,c]);S=z;T=[]
  for n in range(10):
   R=adjust_b(S,b)
   if R['rank']<S['rank']:T.append(dict(stage='p4',**R));print((a,b,c),'p4',S['rank'],R['rank'],flush=True)
   X=adjust_ac(R,a,c)
   if X['rank']<R['rank']:T.append(dict(stage='p2/p7',**X));print((a,b,c),'p2/p7',R['rank'],X['rank'],flush=True)
   if S['rank']==X['rank']:break
   S=X
  else:raise RuntimeError('not stabilized')
  O.append(dict(shape=z['shape'],orientation=z['orientation'],prior_D64=z['rank'],stages=T,final=S));print((a,b,c),z['rank'],S['rank'],flush=True)
 (D/'audit_D65_joint_all_axes_coordinate_descent_result.json').write_text(json.dumps(dict(scope='exact alternating width/gauge coordinate block descent, not joint-global minimum; complete relative p4 all positive widths and p2+p7 fixed-cutoff subproblems; Q leaf prices',cases=O,elapsed=time.time()-t),indent=2)+'\n')
if __name__=='__main__':run([tuple(map(int,s.split(',')))for s in sys.argv[1:]])
