#!/usr/bin/env python3
from ragged_pan import *
sys.path.insert(0,str(H.parent/'integral-square'))
from compare_square import adaptive_table
data=load();cap=36;owner=[((8,8,8),336,'D1047'),((8,12,12),720,'D1071'),((8,16,16),1248,'D1069'),((12,16,16),1824,'D1069'),((16,16,20),2928,'D1069')]
for n in range(4,cap+1,4):
 d=n//2+1;r=2*(d**3-d)//3+2*d**3+7*d*d;owner.append(((n,)*3,r,'signed Pan'))
C,K=prior(cap,data,owner)
for n in [19,21,23,25]:
 q=(n+1)//2;C[(n,)*3]=min(C[(n,)*3],C[(q,)*3]+3*(q**3+3*q*q))
X=adaptive_table(C,data,[19,21,23,25])
f=H/'adaptive-odd-matched.json';f.write_text(json.dumps(X,indent=2)+'\n');print(f,sh(f),flush=True)
