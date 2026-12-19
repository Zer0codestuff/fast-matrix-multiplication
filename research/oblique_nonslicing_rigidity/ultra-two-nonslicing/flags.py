"""Intersect necessary budget/gain tests from all seven anchor product superspaces.
Independently remove a coin only when forcing one copy would violate a span bound.
"""
from pathlib import Path
from itertools import product
from math import prod
import json
from rank_profile import fee,fees

def maxgain(coins,j,b):
 best={}
 for shape,k,gs in coins:best[k]=max(best.get(k,0),gs[j]);
 dp=[0]*(b+1)
 for i in range(1,b+1):dp[i]=max([dp[i-1]]+[g+dp[i-k] for k,g in best.items() if k<=i])
 return dp

def possible(t,b,wanted):
 V=prod(t);P=[(p,fee(p),prod(p)) for p in product(*(range(1,d+1) for d in t)) if p!=t];unresolved=[]
 for q,r,v in P:
  if r*v==0 or r>b or r*wanted>v*b:continue
  # S ranges over imX⊗imY⊗imZ with any proper subset of factors expanded to full.
  S=sorted(set(tuple(q[i] if z[i] else t[i] for i in range(3)) for z in product([0,1],repeat=3))-{t},key=prod)
  dims=list(map(prod,S));C=[]
  for p,k,w in P:
   if k*v<r*w or k>b-r:continue
   gs=[w-prod(max(0,a+c-e) for a,c,e in zip(p,s,t)) for s in S]; C.append((p,k,gs))
  n=b-r
  while C:
   cnt=len(C)
   for j,d in enumerate(dims):
    if d>=wanted:continue
    dp=maxgain(C,j,n)
    if d+dp[n]<wanted:C=[];break
    C=[coin for coin in C if d+coin[2][j]+dp[n-coin[1]]>=wanted]
    if not C:break
   if len(C)==cnt:break
  if C or v>=wanted:unresolved.append([q,len(C)])
 return unresolved
if __name__=='__main__':
 t=(7,7,9); H=40;f=fees(t,H);out=[]
 for b in range(300,321):
  lower=prod(t)-next(j for j,k in enumerate(f) if k<=b); h=lower
  while h<prod(t) and possible(t,b,h+1):h+=1
  row=dict(budget=b,attained=lower,upper=h,unresolved_at_first_gap=possible(t,b,lower+1) if lower<h else []);out.append(row)
 print(json.dumps(out,indent=2))
