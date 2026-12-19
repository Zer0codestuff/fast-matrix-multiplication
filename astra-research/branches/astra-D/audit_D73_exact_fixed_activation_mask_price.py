"""Exact branch-and-bound of F30 mask-price relaxation under each fixed chart's activation caps."""
from collections import Counter
from fractions import Fraction
from math import inf
from pathlib import Path
import hashlib,json,time
from audit_D68_nonuniform_slice_cost_floor import case,D
E=D.parent/'astra-E';raw=(E/'F30-CHANNEL-LOWER-r5-codim5-inequalities.json').read_bytes();J=json.loads(raw);S=J['constraints'];n=23;m0=(1<<23)-1
assert J['r']==5
if max((r for m,r in S if m==m0),default=0)<31:S=S+[[m0,31]]

def solve(Z):
 U=Z['per_pair_max_t'];C=Z['per_pair_prices'];u=sum(U);budget=u-31;assert 0<=budget<=46
 raw=[]
 caps=U[:]
 for m,r in S:
  v=sum(U[i]for i in range(n)if m>>i&1)-r;assert v>=0
  for i in range(n):
   if m>>i&1:caps[i]=min(caps[i],v)
  raw.append((m,v))
 mask=sum(1<<i for i in range(n)if caps[i]>0);B0={}
 for m,s in raw:
  m &=mask
  if not m or sum(caps[i]for i in range(n)if m>>i&1)<=s:continue
  B0[m]=min(B0.get(m,s),s)
 H=list(B0.items());I=[[(j,s)for j,(m,s)in enumerate(H)if m>>i&1]for i in range(n)];
 ids=sorted((i for i,r in enumerate(caps)if r),key=lambda i:(-len(I[i]),-(C[i][U[i]]-C[i][U[i]-caps[i]])))
 delta=[tuple(C[i][U[i]]-C[i][U[i]-v]for v in range(caps[i]+1))for i in ids];F=[[0]*(budget+1)for _ in range(len(ids)+1)]
 for j in range(len(ids)-1,-1,-1):
  for b in range(budget+1):F[j][b]=max(value+F[j+1][b-d]for d,value in enumerate(delta[j])if d<=b)
 ss=[s for m,s in H];nodes=0;bad=0;bound=0;best=0;sol=[0]*n;use=sol[:]
 def rec(k,b,r):
  nonlocal nodes,bad,bound,best,sol
  nodes+=1
  if r+F[k][b]<=best:bound+=1;return
  if k==len(ids):
   if r>best:best=r;sol=use[:]
   return
  i=ids[k];e=min(b,caps[i],*(tuple(ss[j]for j,s in I[i])or(b,)))
  bad+=min(b,caps[i])-e
  for d in range(e,-1,-1):
   use[i]=d
   for j,s in I[i]:ss[j]-=d
   rec(k+1,b-d,r+delta[k][d]);
   for j,s in I[i]:ss[j]+=d
  use[i]=0
 rec(0,budget,0)
 T=[u-v for u,v in zip(U,sol,strict=True)];assert sum(T)>=31 and all(sum(T[i]for i in range(n)if m>>i&1)>=r for m,r in S)
 old=Z['prescribed_uncompressed_rank'];r=sum(C[i][T[i]]for i in range(n));assert r==old-best
 return dict(shape=Z['shape'],label=Z['label'],original=old,exact_minimum_mask_relaxation_fixed_cap=r,potential=best,exact_optimal_t=T,channel_sum=sum(T),initial_channel_cap=u,remaining_deficit_budget=budget,per_group_deficit_caps=caps,relevant_constraints=len(H),search_nodes=nodes,upper_bound_pruned=bound,mask_deficit_pruned=bad)
if __name__=='__main__':
 L=json.loads((D/'audit_D68_nonuniform_slice_cost_floor_result.json').read_text());J=json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text());L=[z for z in L if z['shape'][2]%7==5];L.extend(case('D67',j['final'])for j in J if j['orientation'][2]%7==5);R=[];t=time.time()
 for z in L:
  R.append(solve(z));print(R[-1],flush=True)
 (D/'audit_D73_exact_fixed_activation_mask_price_result.json').write_text(json.dumps(dict(scope='exact lower and feasible optimum of fixed-activation-capped F30 integer mask model over known inner price table, not a physical or arbitrary tensor rank claim',input_mask_sha256=hashlib.sha256(raw).hexdigest(),results=R,elapsed=time.time()-t),indent=2)+'\n')
