#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys,time,json
import numpy as np
from F618_general_live_state_projection_screen import data,conv,wt,Wt,ms,A,D
P=Path(__file__).parent
def maybe_nn(a,b):
 if a>=0 and b>=0:return True
 if a<0 and b<=0:return False
 return a*a>=11*b*b if a>=0 else a*a<=11*b*b
def target(s):
 a,b=Wt[conv(s)];return 3*a+11*b,a+3*b
def run(s,h):
 cids,R,Q=data(s,h)
 M=A[np.ix_(R,cids)]
 known={};Bs=tuple(map(int,D[cids]))
 for i,p in zip(range(len(R)),Q):
  a,b=Wt[conv(p)]
  code=int(sum((1<<j) for j,d in enumerate(M[i]) if d))
  if code and (code not in known or maybe_nn(known[code][0]-a,known[code][1]-b)):known[code]=(a,b,R[i])
 f=[(m,a,b,r) for m,(a,b,r) in known.items() if not any((o&m)==m and o!=m and maybe_nn(a-x,b-y) for o,(x,y,rr) in known.items())]
 n=len(cids);Ai=[[i for i,(m,a,b,r) in enumerate(f) if m>>j&1] for j in range(n)]
 C=[[j for j in range(n) if m>>j&1] for m,a,b,r in f]
 # It suffices to find a price strictly below target. Objective is exact pairs.
 ta,tb=target(s)
 def lt(x,y):
  return not maybe_nn(x[0]-y[0],x[1]-y[1])
 def rank(lower,remaining):
  return not maybe_nn(lower[0]-remaining[0],lower[1]-remaining[1])
 minpr=[]
 for ids in Ai:
  z=None
  for i in ids:
   t=f[i][1:3]
   if z is None or maybe_nn(z[0]-t[0],z[1]-t[1]):z=t
  assert z is not None
  minpr.append(z)
 best={};steps=0
 def dfs(bs,re,choice):
  nonlocal steps
  steps+=1
  if maybe_nn(-re[0],-re[1]):return None
  if not any(bs):return choice
  old=best.get(bs)
  if old is not None and not lt(old,re):return None
  best[bs]=re
  idx=-1;key=None
  for j,b in enumerate(bs):
    if b:
     lo,hi=minpr[j]; c=(b*lo,b*hi)
     if not rank(c,re):return None
     k=(len(Ai[j]),-(c[0]+c[1]*11**.5))
     if key is None or k<key:key=k;idx=j
  for i in Ai[idx]:
    m,a,b,r=f[i]
    rr=(re[0]-a,re[1]-b)
    if maybe_nn(-rr[0],-rr[1]):continue
    u=list(bs)
    for j in C[i]:u[j]=max(0,u[j]-1)
    ret=dfs(tuple(u),rr,choice+(i,))
    if ret is not None:return ret
  return None
 R=dfs(Bs,(ta,tb),())
 return dict(s=s,c=h,cuts=n,choices=len(f),nodes=steps,violator=None if R is None else [f[i][1:] for i in R])
if __name__=="__main__":
 G=json.loads((P/'F618_GENERAL_PROJECTION_SCREEN_1_0.json').read_text())
 T=[];t=time.time()
 for j,(s,h,*rest) in enumerate(G['fail']):
  try:r=run(s,h)
  except (ValueError,RecursionError) as e:
   print(s,h,e,flush=True);continue
  T.append(r)
  if j%100==0:print(j,len(T),sum(t['violator'] is None for t in T),round(time.time()-t,2),flush=True)
 f=P/'F619_EXACT_INTEGER_PROJECTION_COVER.json';f.write_text(json.dumps(T,separators=(',',':'))+'\n')
 print('done',len(T),sum(t['violator'] is None for t in T),round(time.time()-t,2))
