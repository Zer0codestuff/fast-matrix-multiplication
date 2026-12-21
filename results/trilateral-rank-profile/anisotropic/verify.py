from fractions import Fraction as F
from itertools import product
import json

def clip(A,B,S):
    K=A+B-S
    x=min(A,max(F(0),K-B,K/2))
    return x,K-x

def omega(x,y,z):
    a,b,c=sorted((x,y,z),reverse=True)
    if not(a+b):return a+b
    if c<=a*b/(a+b):return a+b
    return (a*b+a*c+b*c)**2/(4*a*b*c)

count=0; unequal=0;saturated=0
for a,b,c in product(range(1,12),repeat=3):
    if not a>=b>=c:continue
    a,b,c=(F(k,4) for k in (a,b,c))
    for s8 in range(int(c*8)+1):
        s=F(s8,8)
        v=(*clip(a,b,s),c)
        cases=[(*clip(a,c,s),b),(*clip(b,c,s),a)]
        if a-s>=b:
            assert sorted(v)==sorted((a-s,b,c));saturated+=1
        else:
            assert sorted(v)==sorted(((a+b-s)/2,(a+b-s)/2,c))
        for u in cases:
            assert sum(v)==sum(u) and min(v)>=min(u) and max(v)<=max(u)
            assert omega(*v)<=omega(*u)
            count+=1
            if omega(*v)<omega(*u):unequal+=1
print(json.dumps(dict(exact_majorization_comparisons=count,
                      strict_cost_comparisons=unequal,saturated_cases=saturated),
                 indent=2,sort_keys=True))
