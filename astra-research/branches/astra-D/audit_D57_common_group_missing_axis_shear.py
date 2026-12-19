"""Literal exact support sweep of one elementary missing-axis shear + all balanced coordinate subsets."""
from collections import defaultdict,Counter
from itertools import combinations,product
import json,sys
from fractions import Fraction as F
from audit_D57_common_group_missing_axis import pricing,Q,A,D,groups,S,R
p=Q[2]
def supports(T):return (tuple(sum(1<<j for j in {b for a,b in u[1]})for u in T),tuple(sum(1<<j for j in {a for a,b in u[2]})for u in T))
def ratio(X,Y):
 if not X or X.keys()!=Y.keys():return None
 z=min(X);r=F(X[z],Y[z]);return r if all(X[k]==r*Y[k]for k in X)else None

def changed(a,b,r):
 U=[]
 for X,Y,Z in A:
   Y=defaultdict(F,Y);Z=defaultdict(F,Z)
   for i in range(Q[1]):Y[i,b]+=r*Y[i,a]
   for i in range(Q[0]):Z[a,i]-=r*Z[b,i]
   U.append((X,{k:v for k,v in Y.items()if v},{k:v for k,v in Z.items()if v}))
 return U

def certificates():
 T={supports(A):(-1,-1,F(0))};total=0
 for a,b in product(range(p),repeat=2):
  if a==b:continue
  M=set()
  for X,Y,Z in A:
    r=ratio({i:w for (i,j),w in Y.items()if j==b},{i:w for (i,j),w in Y.items()if j==a})
    if r:M.add(-r)
    r=ratio({j:w for (i,j),w in Z.items()if i==a},{j:w for (i,j),w in Z.items()if i==b})
    if r:M.add(r)
  for r in M:
    # Distinct exact support pair arrays are all that the missing-axis cost sees.
    T.setdefault(supports(changed(a,b,r)),(a,b,r));total+=1
 return T,total

def verify(K):
 a,b,r=K;T=A if not r else changed(a,b,r);C=defaultdict(F)
 for X,Y,Z in T:
  for (x,a),(y,b),(z,c) in product(X.items(),Y.items(),Z.items()):C[x,y,z]+=a*b*c
 assert {k:v for k,v in C.items()if v}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,Q))}
 return 56**2

def run(cases):
 T,total=certificates();print('shear parameter candidates',total,'distinct supports',len(T),flush=True);O=[]
 for a,b,n in cases:
  L=n//p;r=n%p;pr=pricing(a,b,n);best=(None,None,None,None)
  for (X,Y),K in T.items():
   for h in combinations(range(p),r):
    m=sum(1<<a for a in h);H=tuple(bool(x&m and y&m)for x,y in zip(X,Y));weights=Counter(2*L+H[u]+H[v]for u,v in groups);cost=sum(pr[k]*w for k,w in weights.items())
    if best[0] is None or cost<best[0]:best=cost,K,h,weights
  cost,K,h,weights=best
  O.append(dict(shape=tuple(sorted((2*a,4*b,n))),width_dims=(2*a,4*b,n),ungrouped_from_prior=R[tuple(sorted((2*a,4*b,n)))],balanced_optimal_one_shear=cost,perturbation=[K[0],K[1],str(K[2])],wide_mask=h,exact_outer_coefficient_count=verify(K),leaf_hist=[[a,b,w,s,pr[w]]for w,s in sorted(weights.items())]));print(O[-1],flush=True)
 (D/'audit_D57_common_group_missing_axis_shear_result.json').write_text(json.dumps(dict(scope='complete one elementary shear gauge along missing p7 at balanced widths, all coordinate allocations of wide slots, exact rational outer and fixed two uniform other axes',source=S['file'],all_shear_parameters=total,distinct_supports=len(T),cases=O),indent=2)+'\n')
if __name__=='__main__':run([tuple(map(int,s.split(',')))for s in sys.argv[1:]])
