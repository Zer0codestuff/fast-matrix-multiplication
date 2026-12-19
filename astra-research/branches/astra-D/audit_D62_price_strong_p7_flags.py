"""Price the complete p7 Pareto atlas after same-ring strongest available matched closure."""
from collections import Counter
from pathlib import Path
import json,subprocess,time
from audit_D58_integral_ragged_group_prices import D,N,base,closure,loop,shape
P=D/'audit_D61_group_p7_price_independent_result.json';J=json.loads(P.read_text());Z,_p,_h=loop(base,False);Z,_p,_h=loop(Z,True)
A0=D/'audit_D59_integral_joint_ragged_result.json'
A1=D/'audit_D60_integral_group_p4_budget_result.json'
for p in (A0,A1):
 if p.exists():
  for y in json.loads(p.read_text())['cases']:
   m=tuple(y['shape']);Z[m]=min(Z[m],y['rank'])
Z=closure(Z)
Qn=96;K=[(a,b,c)for a in range(1,Qn+1)for b in range(a,Qn+1)for c in range(b,Qn+1)];Q=dict(zip(K,map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))
for j in json.loads((D/'audit_E_F12_additional_two_width_result.json').read_text())['targets']:
 k=tuple(j['shape']);Q[k]=min(Q[k],j['strongest_all_two_level'])
for k,v in [((32,57,64),52500),((32,59,64),54384),((49,84,96),153610),((32,48,58),41453)]:Q[k]=min(Q[k],v)

def run(A,top,mode):
 M={};contrasts=[]
 for U in J:
  r=U['threshold'];Y=U['exact_Q_full_frontier'];Y=[(k,v)for k,v in Y if mode=='Q'or not isinstance(v,dict)or v.get('ring')=='Z']
  if not Y:continue
  for a in range(1,top//2+1):
   for b in range(1,top//4+1):
    for c in range(7+r,top+1,7):
     g=shape((2*a,4*b,c));low=c//7;K=[A[shape((a,b,2*low+i))]for i in range(3)]
     def price(p):h,z=p;return K[2]*h+K[0]*z+K[1]*(23-h-z)
     base=min(price(p)for p,g0 in U['integral_one_shear_frontier']);k,w0=min((price(p),i)for i,(p,v)in enumerate(Y));p,W=Y[w0]
     if k>=base:continue
     z=dict(shape=g,orientation=(2*a,4*b,c),rank=k,prior=A[g],one_shear_grouped=base,profile=p,gauge=W,threshold=r,leaf_histogram=[((a,b,2*low+i),t,K[i])for i,t in enumerate((p[1],23-sum(p),p[0]))if t]);contrasts.append(z)
     if k<A[g] and (g not in M or k<M[g]['rank']): M[g]=z
 H=sorted(M.values(),key=lambda z:-(z['prior']-z['rank']));P2=sorted(contrasts,key=lambda z:-(z['one_shear_grouped']-z['rank']))
 return dict(ring=mode,new_against_same_scope_prior=len(H),improve_over_same_shape_one_shear=len(P2),cases=H,comparison_examples=P2[:12])
R0=[run(Z,N,'Z'),run(Q,Qn,'Q')]
(D/'audit_D62_price_strong_p7_flags_result.json').write_text(json.dumps(dict(Z_prior_includes_D60=A1.exists(),thresholds=[x['threshold']for x in J],results=R0),indent=2)+'\n')
for r in R0:print({k:v if k not in ('cases','comparison_examples')else v[:6]for k,v in r.items()},flush=True)
