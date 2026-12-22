#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f247-replay'/'check_f247.py'
prefix=src.read_text().split('J=[3,5,7]')[0]
exec(compile(prefix,str(src),'exec'))
from itertools import product
from collections import Counter
A=[1]
for _ in range(6):A.append(gmul(A[-1],2))
assert A==[1,2,4,3,6,7,5]
B=[-1,0,0,1,0,1,1]
C=[-1,1,1,0,1,0,0]
assert [sum(B[j]*C[(i-j)%7] for j in range(7)) for i in range(7)]==[4,0,0,0,0,0,0]
weights=Counter(sum(w) for w in product((0,1),repeat=7) if all(sum(C[j]*w[(i+j)%7] for j in range(7))%2==0 for i in range(7)))
assert weights=={0:1,3:7,4:7,7:1}
def comp(s,k):
    if k==1:yield (s,);return
    for a in range(s+1):
        for x in comp(s-a,k-1):yield (a,)+x
m=4;N=3*m;r=23
T=[[trace(gmul(a,u)) for u in range(1,8)] for a in range(1,8)]
passed_parity=0;passed_triangle=0;tested=0
for s in comp(4*r-7*N,7):
    tested+=1
    v=[]
    for a in range(7):
        x=4*N-2*r+sum(T[a][u]*s[u] for u in range(7))
        if x%2:break
        v.append(x//2)
    if len(v)<7 or min(v)<0 or sum(v)!=r:continue
    passed_parity+=1
    if any(v[a-1]>sum(s[gmul(ginv(a),u)-1] for u in [3,5,7]) for a in range(1,8)):continue
    passed_triangle+=1
assert passed_triangle==0
print(json.dumps(dict(status='PASS',exponent_labels=A,compositions_tested=tested,passed_initial_parity=passed_parity,passed_triangle_bound=passed_triangle,kernel_weights=weights),indent=2))
