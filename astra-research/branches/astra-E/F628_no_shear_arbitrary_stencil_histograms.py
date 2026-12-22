#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from collections import Counter
import json
from F616_fractional_projection_cut_saturated import kat,Wt,coords,marker
P=Path(__file__).parent
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def scale(x,t):return(x[0]*t,x[1]*t)
def sub(x,y):return(x[0]-y[0],x[1]-y[1])
def nn(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    return a*a>=11*b*b if a>=0 else a*a<=11*b*b
W=[Wt[tuple(15^((q>>(2-i)&1)<<m) for i,m in enumerate(marker))] for q in range(8)]
out=[]
for s,ws in sorted(Wt.items()):
 M=sum((a>>z&1)<<(2-i) for i,(a,z) in enumerate(zip(s,marker)))
 flags=[q for q in range(8) if q&M==q]
 R={q:kat(tuple(t&~(((q>>(2-g))&1)<<m) for g,(t,m) in enumerate(zip(s,marker))),None) for q in flags}
 cuts=[([j for j,f in enumerate(flags) if not q&f],r) for q,r in R.items()]
 tar=(3*ws[0]+11*ws[1],ws[0]+3*ws[1]);a=[]
 cap=[]
 for f in flags:
   n=0
   while not nn(sub(scale(W[f],n),tar)):n+=1
   cap.append(n-1)
   if f.bit_count()>1:cap[-1]=min(cap[-1],1)
 def dfs(u,cost):
   i=len(u)
   if any(sum(u[j] if j<i else cap[j] for j in js)<lb for js,lb in cuts):return
   if i==len(flags):
      a.append(tuple(u));return
   f=flags[i]
   for n in range(cap[i]+1):
      if n and any(v and (f&e).bit_count()>1 for v,e in zip(u,flags)):continue
      z=add(cost,scale(W[f],n))
      if nn(sub(z,tar)):break
      dfs(u+[n],z)
 dfs([],(0,0))
 out.append(dict(s=256*s[0]+16*s[1]+s[2],m=M,budgets=R,strict=a,flags=flags))
f=P/'F628_EXACT_NO_LOOKAHEAD_ARBITRARY_HISTOGRAMS.json'
f.write_text(json.dumps(out,separators=(',',':'))+'\n')
print('verified',sum(not r['strict'] for r in out),'of',len(out))
bad=[r for r in out if r['strict']]
print('strict profile families',Counter((tuple(r['budgets'].values()),tuple(r['strict'])) for r in bad))
