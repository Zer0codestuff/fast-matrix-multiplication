"""Refine the tied-cell transfer obstruction via exact MM hyperplane lower bounds."""
import argparse,functools,json,itertools
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--max-rank',type=int,default=12);a=p.parse_args()
def price(u,w,r,x,y,flag):
    U=u-x;W=w-y
    q=max(U-min(r-W,u*y),W-min(r-U,w*x))
    if flag and y==1:q=max(q,U-3)  # 12 for a 3x2-input hyperplane.
    if flag and x==1:q=max(q,W-3)
    return q
@functools.cache
def cost(u,w,r,b,c,k,flag):
    if not k:return 0,()
    best=10**6;arg=None
    for i,j in itertools.product(range(min(b,6)+1),range(min(c,6)+1)):
        z,P=cost(u,w,r,b-i,c-j,k-1,flag)
        val=z+price(u,w,r,i,j,flag)
        if val<best:best=val;arg=((i,j),)+P
    return best,arg
baseline=json.load(open('FMM-A899-colored-correction-dimensional-dp-max9.json'))
out=[]
for r in range(1,a.max_rank+1):
    record={}
    for mode in ('old','hyperplane'):
        b=0;arg=None;cases=[]
        for u,w in itertools.product(range(1,r+1),repeat=2):
            if u>w or u*w<r or 3*(u+w)-4*r>=0:continue
            val,V=cost(u,w,r,u,w,4,mode=='hyperplane')
            x=dict(mode_dims=[u,w],cell_intersections=V,cost=val)
            if val<b:b=val;arg=x
            if val<0:cases.append(x)
        record[mode]=dict(deltalb=b,first=arg,negative=cases)
    if r<=len(baseline):assert record['old']['deltalb']==baseline[r-1]['refined']['deltalb']
    print(r,record['old']['deltalb'],record['hyperplane']['deltalb'],record['hyperplane']['first'],flush=True)
    out.append(dict(r=r,**record))
    cost.cache_clear()
with Path(f'FMM-A900-colored-correction-hyperplane-dp-max{a.max_rank}.json').open('x')as f:
    json.dump(out,f,indent=2);f.write('\n')
