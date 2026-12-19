"""Exact rational dual bounds for nonuniform group prices using independently exact F30 masks."""
from fractions import Fraction as F
from math import floor,ceil
from pathlib import Path
import hashlib,json,time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix,csr_matrix
from audit_D68_nonuniform_slice_cost_floor import solve,case,D
from audit_D57_common_group_missing_axis import groups
E=D.parent/'astra-E';raw=(E/'F30-CHANNEL-LOWER-r5-codim5-inequalities.json').read_bytes();J=json.loads(raw);assert [tuple(g)for g in J['groups']]==groups and J['r']==5
M=J['constraints'];full=(1<<23)-1
M=M+[[full,31]]if max((r for m,r in M if m==full),default=0)<31 else M
n=len(groups)

def exact_dual(P,H,full,weights):
 sums=[F(0)]*n;r0=F(0)
 for (mask,r),z in zip(M,weights,strict=True):
  assert z>=0
  if not z:continue
  r0+=z*r
  for g in range(n):
   if mask>>g&1:sums[g]+=z
 simple=r0+sum(min(P[g][t]-t*sums[g]for t in range(H[g]+1))for g in range(n))
 A=[[F(v)-sums[g]*k for k,v in enumerate(B)]for g,B in enumerate(P)];discrete=solve(A,H,full)['price_floor']+r0
 return simple,discrete

def run(Z,fixed=True):
 P=Z['per_pair_prices'];H=Z['per_pair_max_t']if fixed else [2]*n;H0=Z['per_pair_max_t']
 assert all(sum(H0[i]for i in range(n)if m>>i&1)>=r for m,r in M);p0=sum(q[0]for q in P);base=[(i,t)for i in range(n)for t in range(H[i]+1)];d=len(base)
 A=lil_matrix((len(M),d),dtype=float);B=lil_matrix((n,d),dtype=float);C=[]
 for j,(i,t)in enumerate(base):
  B[i,j]=1;C.append(P[i][t]-P[i][0])
  if t:
   for k,(m,r)in enumerate(M):
    if m>>i&1:A[k,j]=-t
 out=linprog(C,A_ub=A.tocsr(),b_ub=[-r for m,r in M],A_eq=B.tocsr(),b_eq=[1]*n,bounds=(0,None),method='highs');assert out.success
 dual=[max(0.,-float(x))for x in out.ineqlin.marginals];X=[]
 for den in (1,10,100,1000,10000,100000,1000000,10000000):
  for meth in (round,floor):
   w=[F(meth(v*den),den)for v in dual];a,b=exact_dual(P,H,31,w);X.append((b,a,den,meth.__name__,w))
 b,a,d,m,w=max(X,key=lambda z:(z[0],z[1],-z[2]));base=solve(P,H,31)['price_floor'];f=ceil(max(b,F(base)));K=dict(label=Z['label'],shape=Z['shape'],fixed_witness_activation_caps=fixed,plain_Yang_integer_knapsack=base,max_composite_dual_integer_knapsack_price_floor=f,exact_plain_dual=str(a),exact_dual_plus_Yang_knapsack=str(b),numerical_LP_only=p0+out.fun,rounding_den=d,rounding_method=m,used_mask_multipliers=[(mask,r,str(v))for (mask,r),v in zip(M,w,strict=True)if v],known_recipe_price=Z['prescribed_uncompressed_rank']);return K

if __name__=='__main__':
 J0=json.loads((D/'audit_D68_nonuniform_slice_cost_floor_result.json').read_text());Z=[z for z in J0 if z['shape'][2]%7==5 and z['shape'][0]>=40];D67=json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text());Z +=[case('D67',w['final'])for w in D67 if w['orientation'][2]%7==5];L=[];t=time.time()
 for z in Z:
  for b in (True,False):
   O=run(z,b);L.append(O);print({k:v if k!='used_mask_multipliers'else len(v)for k,v in O.items()},flush=True)
 (D/'audit_D70_exact_price_lp_dual_result.json').write_text(json.dumps(dict(shape_count=len(Z),constraint_count=len(M),constraint_sha256=hashlib.sha256(raw).hexdigest(),scope='group-label priced channel model, lower bounds proven by exact nonnegative rational dual certificate against exact F30 masks and Yang scalar sum; not global MM rank lower bounds',results=L,elapsed=time.time()-t),indent=2)+'\n')
