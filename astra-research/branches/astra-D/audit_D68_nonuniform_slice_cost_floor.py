"""Exact weighted pricing relaxation of Yang high-slice rank lower bound, heterogeneous A/B widths."""
from collections import Counter
from pathlib import Path
import json,sys
from audit_D65_joint_all_axes_coordinate_descent import transform,group,prices,shape,D
NLOW=(0,8,14,20,25,31,37,43)

def solve(P,H,low):
 Q={0:(0,())}
 for Z,k in zip(P,H,strict=True):
  S={}
  for s,(r,p) in Q.items():
   for e in range(k+1):
    n=s+e;v=(r+Z[e],p+(e,))
    if n not in S or v<S[n]:S[n]=v
  Q=S
 v,p,s=min((r,q,s)for s,(r,q) in Q.items()if s>=low);assert sum(p)==s
 return dict(price_floor=v,chosen_t=p,channel_sum=s)

def case(name,R):
 M=tuple(map(sum,R['partitions']));a,b,c=M;q=c//7;r=c%7;W=R['partitions'];assert sorted(W[2])==[q]*(7-r)+[q+1]*r
 T=group(transform(R['gauges']),W);f=[[prices[shape((a,b,2*q+i))]for i in range(3)]for a,b,c in T];u=[c-2*q for a,b,c in T];assert all(k in (0,1,2)for k in u) and all(Y[0]<=Y[1]<=Y[2]for Y in f)
 p=sum(H[k]for H,k in zip(f,u));assert p==R['rank'];m=NLOW[r]
 A=solve(f,[2]*23,m);B=solve(f,u,m);assert A['price_floor']<=B['price_floor']<=p
 return dict(label=name,shape=M,pricing_source='D F12-homogeneous cap96 fixed point incl final F05 with exact explicit Yang scalar rank lower, not a lower bound for true matrix multiplication rank',prescribed_uncompressed_rank=p,lower_channels=m,observed_activations=sum(u),per_pair_max_t=u,base_price=sum(v[0]for v in f),unfixed_G_floor=A,fixed_G_floor=B,fixed_G_gap=p-B['price_floor'],maximal_config_price_gap=p-A['price_floor'],per_pair_prices=f)
if __name__=='__main__':
 L=[];R=json.loads((D/'audit_D64_joint_p2_p7_exact_price_result.json').read_text())['ranks'];V=json.loads((D/'audit_D65_joint_all_axes_coordinate_descent_result.json').read_text())['cases'];
 for x in R:L.append(case('D64',x))
 for x in V:
  if x['stages']:L.append(case('D65',x['final']))
 J=json.loads((D/'46x92x82_m141518_Q_D62-full-p7-atlas-certificate.json').read_text());L.append(case('D62',dict(rank=J['rank'],partitions=J['partitions'],gauges=[[[str(i==j)for k in range(2)]for j in range(2)]for i in range(2)] if False else [[['1' if i==j else '0'for i in range(d)]for j in range(d)]for d in (2,4)]+[J['ga_full']])))
 (D/'audit_D68_nonuniform_slice_cost_floor_result.json').write_text(json.dumps(L,indent=2)+'\n')
 for z in L:print({k:v if not isinstance(v,dict)else v['price_floor']for k,v in z.items()if k not in ('pricing_source','per_pair_max_t','per_pair_prices')},flush=True)
