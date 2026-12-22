#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from collections import defaultdict
import json
from F637_visible_coordinate_trim_and_gauged_classical import prepare,add,sub,nn,target,Wt,conv,coords
P=Path(__file__).parent
def run(s,h):
 pos,tr,vis=prepare(s,h)
 v0=[a for a in coords if a in vis]
 key={a:1<<i for i,a in enumerate(v0)}
 T={}
 for x in product(range(1,16),repeat=3):
    A=[a for a in vis if all(x[g]>>j&1 for g,j in enumerate(a))]
    if not A or any(a not in key for a in A):continue
    M=sum(key[a]for a in A)
    q=tr(x)
    w=Wt[conv(pos(q))]
    if M not in T or not nn(sub(w,T[M][0])):
       T[M]=(w,q,pos(q))
 n=1<<len(v0);dp={0:((0,0),[])}
 for u in range(n):
    if u not in dp:continue
    v,sel=dp[u]
    for m,(w,t,p)in T.items():
       if u&m:continue
       z=u|m;y=add(v,w)
       if z not in dp or not nn(sub(y,dp[z][0])):dp[z]=(y,sel+[(t,p)])
 w,R=dp[n-1]
 if nn(sub(w,target(s))):return None
 check=0
 for a in vis:
    x=sum(all(t[g]>>j&1 for g,j in enumerate(a))for t,p in R)
    assert x==int(a in coords)
    check+=1
 return dict(s=s,c=h,price=w,target=target(s),terms=R,visible_coefficients_verified=check)
if __name__=="__main__":
 G=json.loads((P/'F634_EXACT_FILTERED_TORUS_CERTIFICATES.json').read_text())['residual']
 T=[]
 for s,h,*rest in G:
   ans=run(s,h)
   if ans is not None:T.append(ans);print(ans,flush=True)
 f=P/'F639_EXACT_GHOST_RECTANGLE_STENCILS.json';f.write_text(json.dumps(T,indent=1)+'\n')
 rows=[(d['s'],[z for t,z in d['terms']])for d in T]
 (P/'F639_REAL_VISIBLE_CLUSTER_ROW_EXTENSIONS.tsv').write_text(''.join(f"{s} {len(q)} "+' '.join(map(str,q))+'\n'for s,q in rows))
 print('done',len(T))
