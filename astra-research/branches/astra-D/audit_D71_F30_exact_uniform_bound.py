"""Certify optimal integral price in F30's exact scalar-relaxation mask model."""
from pathlib import Path
import hashlib,json,subprocess,time
D=Path(__file__).resolve().parent;E=D.parent/'astra-E';raw=(E/'F30-CHANNEL-LOWER-r5-codim5-inequalities.json').read_bytes();J=json.loads(raw);S=J['constraints'];full=(1<<23)-1
assert J['r']==5 and len(J['groups'])==23
S=S+[[full,31]]if max((r for m,r in S if m==full),default=0)<31 else S
prices=(5700,6009,6310)
budget=131100+9475
pairs=[]
for d in range(24):
 for e in range(24-d):
  rank0=2*d+e;r=(23-d-e)*prices[0]+e*prices[1]+d*prices[2]
  if rank0>=31 and r<budget:pairs.append((d,e,0))
assert set(pairs)=={(15,1,0),(14,3,0)};pairs.sort(reverse=True);pairs.append((13,5,1))
X='\n'.join([f'23 {len(S)} {len(pairs)}',*(f'{m} {r}'for m,r in S),*(f'{d} {e} {n}'for d,e,n in pairs)])+'\n';t=time.time()
R=[]
for q,l in zip(pairs,subprocess.check_output([str(D/'audit_D71_F30_exact_count_families.run')],input=X,text=True).splitlines(),strict=True):
 d,e,a,b,c,k,n,f,U,V=map(int,l.split());assert (d,e)==q[:2]
 r=(23-d-e)*prices[0]+e*prices[1]+d*prices[2];W=[2 if U>>i&1 else 1 if V>>i&1 else 0 for i in range(23)]
 if f:
  assert all(sum(x for i,x in enumerate(W)if m>>i&1)>=s for m,s in S);assert W.count(2)==d and W.count(1)==e
 else:assert a==b
 R.append(dict(rank_two=d,rank_one=e,priced_cost=r,outer_subsets_examined=a,outer_subsets_total=b,capacity_excluded=c,residual_bitset_excluded=k,exact_mask_tests=n,assignments_found=f,explicit_assignment=W if f else None));print(R[-1],flush=True)
assert not any(x['assignments_found']for x in R[:2]);assert R[2]['assignments_found']
O=dict(scope='exact optimum of F30 codim5 integer-mask relaxation with fixed uniform dimensions and same cited inner price vector; no global tensor-rank claim, not an actual channel-realization witness',source_sha256=hashlib.sha256(raw).hexdigest(),prices=prices,yang_lower_channel_sum=31,relaxation_lower_bound=budget,explicit_relaxation_feasible=budget,rows=len(S),families=R,elapsed=time.time()-t)
(D/'audit_D71_F30_exact_uniform_bound_result.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='families'},flush=True)
