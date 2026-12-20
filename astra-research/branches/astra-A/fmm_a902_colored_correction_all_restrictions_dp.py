"""Insert all codimension 0..6 slice lower bounds in the transfer DP."""
import argparse,functools,json,itertools
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--max-rank',type=int,default=16);a=p.parse_args()
L=[15,12,11,9,6,3,0]
def price(u,w,r,x,y,L):
    U=u-x;W=w-y
    return max(U-min(r-W,u*y,15-L[y]),W-min(r-U,w*x,15-L[x]))
@functools.cache
def cost(u,w,r,b,c,k,L):
    if not k:return 0,()
    best=10**6;arg=None
    for i,j in itertools.product(range(min(b,6)+1),range(min(c,6)+1)):
        z,P=cost(u,w,r,b-i,c-j,k-1,L)
        val=z+price(u,w,r,i,j,L)
        if val<best:best=val;arg=((i,j),)+P
    return best,arg
baseline=json.load(open('FMM-A900-colored-correction-hyperplane-dp-max14.json'))
out=[]
for r in range(1,a.max_rank+1):
    record={}
    for mode,G in [('hyperplane',(15,12,0,0,0,0,0)),('all_restrictions',tuple(L))]:
        b=0;arg=None;cases=[]
        for u,w in itertools.product(range(1,r+1),repeat=2):
            if u>w or u*w<r or 3*(u+w)-4*r>=0:continue
            val,V=cost(u,w,r,u,w,4,G)
            x=dict(mode_dims=[u,w],cell_intersections=V,cost=val)
            if val<b:b=val;arg=x
            if val<0:cases.append(x)
        record[mode]=dict(deltalb=b,first=arg,negative=cases)
    if r<=len(baseline):assert record['hyperplane']['deltalb']==baseline[r-1]['hyperplane']['deltalb']
    print(r,record['hyperplane']['deltalb'],record['all_restrictions']['deltalb'],record['all_restrictions']['first'],flush=True)
    out.append(dict(r=r,**record))
    cost.cache_clear()
with Path(f'FMM-A902-colored-correction-all-restrictions-dp-max{a.max_rank}.json').open('x')as f:
    json.dump(dict(lower=L,results=out),f,indent=2);f.write('\n')
