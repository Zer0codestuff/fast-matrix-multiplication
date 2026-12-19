"""Finite atlas: two successive cancellation-producing elementary shears, balanced C blocks."""
from collections import Counter,defaultdict
from itertools import product,combinations
from fractions import Fraction as F
from time import time
import json,sys
from audit_D57_common_group_missing_axis import pricing,Q,A,D,groups,S,R
from audit_D57_common_group_missing_axis_shear import supports,ratio
p=Q[2]
def new(T):
 C=[]
 for X,Y,Z in T:
  Y=[{i:v for (i,k),v in Y.items()if k==j}for j in range(p)]
  Z=[{i:v for (k,i),v in Z.items()if k==j}for j in range(p)]
  C.append((Y,Z))
 for a,b in product(range(p),repeat=2):
  if a==b:continue
  H=set()
  for Y,Z in C:
   r=ratio(Y[b],Y[a]);s=ratio(Z[a],Z[b]);
   if r:H.add(-r)
   if s:H.add(s)
  for r in sorted(H):yield a,b,r

def changed(T,g):
 a,b,r=g;U=[]
 for X,Y,Z in T:
   Y=defaultdict(F,Y);Z=defaultdict(F,Z)
   for i in range(Q[1]):Y[i,b]+=r*Y[i,a]
   for i in range(Q[0]):Z[a,i]-=r*Z[b,i]
   U.append((X,{k:v for k,v in Y.items()if v},{k:v for k,v in Z.items()if v}))
 return U

def exact(T):
 H=defaultdict(F)
 for X,Y,Z in T:
  for (x,a),(y,b),(z,c)in product(X.items(),Y.items(),Z.items()):H[x,y,z]+=a*b*c
 assert {k:v for k,v in H.items()if v}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,Q))}
 return 56**2

def run(cases):
 t=time();C={supports(A):()};M=list(new(A));total=0
 for g in M:
  T=changed(A,g);C.setdefault(supports(T),(g,))
  for h in new(T):
   K=supports(changed(T,h));C.setdefault(K,(g,h));total+=1
 print('first shells',len(M),'total eligible second edges',total,'distinct supports',len(C),'generation seconds',time()-t,flush=True)
 O=[]
 for a,b,n in cases:
  L=n//p;r=n%p;pr=pricing(a,b,n);best=(None,None,None,None);P=[(h,sum(1<<j for j in h))for h in combinations(range(p),r)]
  for (X,Y),K in C.items():
   for h,m in P:
    H=tuple(bool(x&m and y&m)for x,y in zip(X,Y));weights=Counter(2*L+H[u]+H[v]for u,v in groups);cost=sum(pr[k]*w for k,w in weights.items())
    if best[0] is None or cost<best[0]:best=cost,K,h,weights
  cost,K,h,weights=best;R0=A
  for g in K:R0=changed(R0,g)
  O.append(dict(shape=tuple(sorted((2*a,4*b,n))),width_dims=(2*a,4*b,n),ungrouped_from_prior=R[tuple(sorted((2*a,4*b,n)))],balanced_optimal=cost,perturbation=[(ga,gb,str(s))for ga,gb,s in K],wide_mask=h,exact_outer_coefficient_count=exact(R0),leaf_hist=[[a,b,w,s,pr[w]]for w,s in sorted(weights.items())]));print(O[-1],flush=True)
 (D/'audit_D57_common_group_missing_axis_two_shears_result.json').write_text(json.dumps(dict(scope='balanced widths along C; all 1/2 successively cancellation-producing elementary shears over Q in base coordinate gauge; zero noncancelling intermediate not excluded, all positions of wide blocks',source=S['file'],first_shell=len(M),second_edges=total,distinct_supports=len(C),seconds=time()-t,cases=O),indent=2)+'\n')
if __name__=='__main__':run([tuple(map(int,s.split(',')))for s in sys.argv[1:]])
