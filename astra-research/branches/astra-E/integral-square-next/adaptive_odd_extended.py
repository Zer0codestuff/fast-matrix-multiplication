#!/usr/bin/env python3
from ragged_pan import *
sys.path.insert(0,str(H.parent/'integral-square'))
from compare_square import adaptive_table
data=load();cap=48;owner=[((8,8,8),336,'D1047'),((8,12,12),720,'D1071'),((8,16,16),1248,'D1069'),((12,16,16),1824,'D1069'),((16,16,20),2928,'D1069')]
for n in range(4,cap+1,4):
 d=n//2+1;r=2*(d**3-d)//3+2*d**3+7*d*d;owner.append(((n,)*3,r,'signed Pan'))
for pattern in ('audit_D58_integral_ragged_group_prices_result.json','audit_D59_integral_joint_ragged_result.json','audit_D60_integral_group_p4_budget_result.json','audit_D79_integral_cross_group_price_result.json'):
    R=json.loads((H.parents[1]/'astra-D'/pattern).read_text())
    for y in R.get('cases',[]):
        if 'shape'in y and 'rank'in y:owner.append((tuple(y['shape']),y['rank'],pattern))
C,K=prior(cap,data,owner)
for n in [19,21,23,25]:
 q=(n+1)//2;C[(n,)*3]=min(C[(n,)*3],C[(q,)*3]+3*(q**3+3*q*q))
for n in [19,21,23,25]:print('extra-local prior',n,C[(n,)*3],K[(n,)*3],flush=True)
X=adaptive_table({k:v for k,v in C.items()if max(k)<=36},data,[19,21,23,25])
f=H/'adaptive-odd-extended.json';f.write_text(json.dumps(X,indent=2)+'\n');print(f,sh(f),flush=True)
