"""Recompute the common scope baseline and exact cap closure in branch D."""
from math import comb,log
import json,time
from pathlib import Path
import audit_E35_closure_independent as D
D.N=128;D.seed_tables(True);time0=time.perf_counter();cohorts={}
for d in range(4,65):
 m=2*d
 odd=D.ro(d)
 D.A.put('E35-strong',(m,m+1,m+1),odd-2*d*(d+1)-4*d-1)
 R=odd-4*d*(d+1)-6*d-2
 D.A.put('E35-strong',(m,m,m+1),R)
 for k in range(1,d-3):
    B=R-k*(6*d+3)-4*comb(k,2)-2*comb(k,3)-k+1
    D.A.put('E38-B+D',(m-k,m,m+1),B)
    for l in range(1,k+1):
       h=(m-k,m-l,m+1);Z=l*(4*d-2*k)+l*(l-1)
       old=B-Z-l*d;new=B-Z-l*(2*d+1)
       if old<=h[0]*h[1]*h[2]:D.A.put('E39-old-AB',h,old)
       cohorts[h]=(new,d,k,l)
before=D.run();print('preceding completed',len(before),time.perf_counter()-time0,flush=True)
for h,(v,*_) in cohorts.items():
 if h in before and v<before[h]:D.A.put('E40-B-complete',h,v)
after=D.run()
def exponent(S):return min((3*log(r)/log(a*b*c),(a,b,c),r)for (a,b,c),r in S.items()if a>1)
F=[];A=[]
for h,v in before.items():
 w=after[h];assert v>=w
 if w<v:
  G=dict(shape=h,prior=v,after=w,savings=v-w,seed=h in cohorts and w==cohorts[h][0])
  F.append(G)
  if G['seed']:A.append(G)
F.sort(key=lambda t:(-t['savings'],t['shape']));A.sort(key=lambda t:(-t['savings'],t['shape']))
tests=[(29,29,33),(31,31,33),(45,45,47),(89,89,91)]
O=dict(cells=len(F),direct=len(A),exponents=[exponent(before),exponent(after)],top_direct=A[:6],examples=[[h,before[h],after[h],cohorts[h][0]]for h in tests],runtime=time.perf_counter()-time0)
Path('audit_E40_double_closure_independent_result.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
