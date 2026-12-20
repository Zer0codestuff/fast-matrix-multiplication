"""Independent min-plus DP and improved projection bound for colored corrections."""
import argparse,functools,json,itertools
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--max-rank',type=int,default=10);a=p.parse_args()
def price(u,w,r,x,y,refined):
    U=u-x;W=w-y
    q=U+W-r
    if not x:q=max(q,W)
    if not y:q=max(q,U)
    if refined:q=max(q,U-min(r-W,u*y),W-min(r-U,w*x))
    return q
@functools.cache
def cost(u,w,r,b,c,k,refined):
    if not k:return 0,()
    best=10**6;arg=None
    for i,j in itertools.product(range(min(b,6)+1),range(min(c,6)+1)):
        z,P=cost(u,w,r,b-i,c-j,k-1,refined)
        q=z+price(u,w,r,i,j,refined)
        if q<best:best=q;arg=((i,j),)+P
    return best,arg
baseline=json.load(open('FMM-A898-colored-correction-dimensional-bound-max8.json'))
out=[]
for r in range(1,a.max_rank+1):
    record={}
    for mode in ('basic','refined'):
        b=0;arg=None;cases=[]
        for u,w in itertools.product(range(1,r+1),repeat=2):
            if u>w or u*w<r or 3*(u+w)-4*r>=0:continue
            val,V=cost(u,w,r,u,w,4,mode=='refined')
            x=dict(mode_dims=[u,w],cell_intersections=V,cost=val)
            if val<b:b=val;arg=x
            if val<0:cases.append(x)
        record[mode]=dict(deltalb=b,first=arg,negative=cases)
    if r<=len(baseline):assert record['basic']['deltalb']==baseline[r-1]['lower_delta']
    print(r,record['basic']['deltalb'],record['refined']['deltalb'],record['refined']['first'],flush=True)
    out.append(dict(r=r,**record))
    cost.cache_clear()
with Path(f'FMM-A899-colored-correction-dimensional-dp-max{a.max_rank}.json').open('x')as f:
    json.dump(out,f,indent=2);f.write('\n')
