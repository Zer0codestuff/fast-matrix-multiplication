"""Combine support-type overcount with projection and rank-one contraction prices."""
import collections,itertools,json
from pathlib import Path
C=[0,3,4,6,9,12,15];gap=[0,0,2,3,3,3,3]
C0=[]
for s in itertools.product(range(3),repeat=8):
    k=sum(gap[x]for x in s)
    if k<=2:C0.append((s[:4],s[4:],k))
out=[];total=collections.Counter()
for row in Path('FMM-A909-two-uncolored-support-types.txt').read_text().splitlines():
    d=tuple(map(int,row.split()[:4]));f=tuple(map(int,row.split()[4:]))
    A=tuple(x//3 for x in d);B=tuple(x%3 for x in d);S=sum(A)+sum(B)
    for l,m,D0 in C0:
        if D0>S-6:continue
        u,w=sum(l),sum(m)
        if not u or not w:continue
        S1=[u-x for x in A];S2=[w-x for x in B]
        if any(s<x for s,x in zip(S1,l))or any(s<x for s,x in zip(S2,m)):continue
        H=[];LU=[];LW=[]
        for a,b,o,p in zip(S1,S2,l,m):
            i,j=a-o,b-p
            H.append(max(i-C[p],j-C[o],i-a*p,j-b*o))
            LU.append(j-1-b*(o-1)if o else 999)
            LW.append(i-1-a*(p-1)if p else 999)
        n=sum(H)
        if n>-3:continue
        cap=[z-3-n for z in H]
        allow_u=any(x<=y for x,y in zip(LU,cap))
        allow_w=any(x<=y for x,y in zip(LW,cap))
        total['linear_prices']+=1
        if not(allow_u or all(not(x&1)for x in f)):continue
        if not(allow_w or all(not(x&2)for x in f)):continue
        total['single_coordinate_test']+=1
        central=(allow_u or not sum(A))and(allow_w or not sum(B))
        if central:total['central_line_test']+=1
        X=dict(deficits=list(zip(A,B)),intersection_u=l,intersection_w=m,dims=[u,w],
               cell_bounds=H,cap=cap,total_delta=n,flags=f,allow_u=allow_u,allow_w=allow_w,central=central)
        out.append(X)
print(dict(total),'distinct shape',len({(tuple(X['deficits']),X['intersection_u'],X['intersection_w'])for X in out}),flush=True)
for x in out[:48]:print(x)
with Path('FMM-A910-two-uncolored-support-prices.json').open('x')as f:
    json.dump(dict(totals=dict(total),survivors=out),f,indent=2);f.write('\n')
