#!/usr/bin/env python3
from pathlib import Path
from fractions import Fraction as Q
import json,time,sys
import numpy as np
from F618_general_live_state_projection_screen import data,conv,wt,Wt,ms,A,D
P=Path(__file__).parent
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def scale(x,t):return(x[0]*t,x[1]*t)
def sub(x,y):return(x[0]-y[0],x[1]-y[1])
def nn(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    return a*a>=11*b*b if a>=0 else a*a<=11*b*b
def f(x):return float(x[0])+float(x[1])*11**.5
def z(x):return [str(u) for u in x]
def target(s):
    a,b=Wt[conv(s)];return 3*a+11*b,a+3*b
def exact(s,h,J):
    cids,rowids,ps=data(s,h)
    idx=[j for j,x in J]
    assert set(idx)<=set(cids)
    V=A[np.ix_(rowids,idx)]
    B=wt[ps];F=np.array([v for j,v in J]);n=len(J)
    act=[i for i in np.flatnonzero(np.abs(V@F-B)<1e-8)]
    piv={}
    for i in act:
        r=list(map(Q,map(int,V[i])));w=tuple(map(Q,Wt[conv(ps[i])]))
        for k in range(n):
            if r[k] and k in piv:
                d=r[k];sx,u=piv[k]
                r=[x-d*t if t else x for x,t in zip(r,sx)];w=sub(w,scale(u,d))
        if not any(r):
            assert w==(0,0)
            continue
        k=next(i for i,v in enumerate(r) if v);d=1/r[k]
        piv[k]=([d*x for x in r],scale(w,d))
        if len(piv)==n:break
    assert len(piv)==n
    x=[None]*n
    for i in range(n-1,-1,-1):
        a,b=piv[i]
        for j in range(i+1,n):
            if a[j]:b=sub(b,scale(x[j],a[j]))
        assert nn(b);x[i]=b
    for i,v in enumerate(V):
        w=Wt[conv(ps[i])]
        for j in np.flatnonzero(v):
            w=sub(w,x[j])
        assert nn(w),(s,h,rowids[i],w)
    total=(0,0)
    for j,b in zip(idx,x):total=add(total,scale(b,int(D[j])))
    assert nn(sub(total,target(s)))
    return [s,h,z(total),[[j,z(b)] for j,b in zip(idx,x) if b!=(0,0)]]
def run(shard=0,mod=1):
 t0=time.time();out=[];bad=[]
 f=json.loads((P/'F618_GENERAL_PROJECTION_SCREEN_1_0.json').read_text())
 for i,(s,h,p,J) in enumerate(f['good']):
  if i%mod!=shard:continue
  try:out.append(exact(s,h,J))
  except AssertionError:bad.append([s,h,p]);continue
  if (i//mod)%1000==0:print(shard,i,len(out),len(bad),round(time.time()-t0,2),flush=True)
 f=P/f'F620_EXACT_FRACTIONAL_ALL_{mod}_{shard}.json';f.write_text(json.dumps(dict(good=out,bad=bad),separators=(',',':'))+'\n')
 print('done',len(out),len(bad),round(time.time()-t0,2),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
