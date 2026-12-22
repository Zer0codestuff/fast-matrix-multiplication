#!/usr/bin/env python3
from pathlib import Path
from itertools import product
import json
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def mul(x,y):return(x[0]*y[0]+11*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sub(x,y):return(x[0]-y[0],x[1]-y[1])
def nn(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    return a*a>=11*b*b if a>=0 else a*a<=11*b*b
w=[[(8,0),(0,2),(-2,2),(-24,8)][q.bit_count()] for q in range(8)]
target=(24,8)
work={}
for c in range(8):
    x,y,z=[c>>k&1 for k in (2,1,0)];m=(0,2&~(2*y+z),3&~(2*z+x))
    R=[7]+[sum(all(not (t>>(2-g)&1) or p[g]!=m[g] for g in range(3)) for p in
          ((2*i+k,2*k+j,2*j+i) for i,k,j in product(range(2),repeat=3))) for t in range(1,8)]
    budgets=[([f for f in range(8) if not f&t],R[t]) for t in range(8)]
    ans=[]
    def dfs(acc,cost):
        i=len(acc)
        if any(sum(acc[j] if j<i else R[0] for j in js)<lb for js,lb in budgets):return
        if i==8:ans.append(tuple(acc));return
        for n in range(8):
            if i.bit_count()>1 and (n>1 or any(n*j and (i&h).bit_count()>1 for h,j in enumerate(acc))):break
            p=add(cost,mul((n,0),w[i]))
            if nn(sub(p,target)):break
            dfs(acc+[n],p)
    dfs([],(0,0))
    work[c]=dict(markers=m,rank_projection_budgets=R,violators=ans)
print(work)
Path('F615_ROOT_ALL_LOCAL_STENCIL_RELAXATION.json').write_text(json.dumps(work,indent=1)+'\n')
