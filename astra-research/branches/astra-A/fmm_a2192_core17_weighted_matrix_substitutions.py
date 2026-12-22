#!/usr/bin/env python3
"""Exact weighting for actual F2 12x10x12 matrix-multiplication subtotal."""
from pathlib import Path
from itertools import product
from fractions import Fraction
from random import Random
import argparse,json,math,time
import numpy as np
from scipy.optimize import linprog
from fmm_a2190_core17_slice_cotangent_weight_lp import tensor,slices,row,rank

def fwht(x):
    y=np.array(x,copy=True)
    b=1
    while b<len(y):
        z=y.reshape((-1,b*2));u=z[:,:b].copy();v=z[:,b:].copy()
        z[:,:b]=u+v;z[:,b:]=u-v;b*=2
    return y

def criterion(A,m,n,mode):
    X,Y,Z,V=A
    return rank(tuple(x^(y<<n)for x,y in zip(X,Y))+tuple(x^(y<<n)for x,y in zip(Z,V)))

def main():
 p=argparse.ArgumentParser();p.add_argument('--tag',default='scan0');p.add_argument('--seconds',type=int,default=125);p.add_argument('--count',type=int,default=75000);a=p.parse_args()
 begin=time.monotonic();rng=Random(2192)
 J=next(x for x in json.load(open('FMM-A2146-open-direct-components-jobs.json'))if x['n']==17)
 d=tuple(J['d']);S,m,n=slices(tensor(J['terms']),d,1);N=1<<d[1]
 B=[0]
 for q in S:B.extend(x^q for x in B[:])
 R=[row(x,n,m)for x in B]; W=[rank(x)for x in R]
 active=np.asarray([[(i&j).bit_count()%2 for j in range(1,N)]for i in range(N)],dtype=np.uint8)
 sign=np.asarray([1,-1],dtype=np.int64)
 spec=np.asarray([int(bool(j))+(((j&1)*(j>>3&1))^((j>>1&1)*(j>>2&1)))for j in range(16)],dtype=np.int64)
 wal=fwht(spec)
 print('weight spectrum',spec,wal,flush=True)
 M=[];H=[];Q=[];exist=set()
 def add(I,t,mu,r):
   k=(I,t,mu,r)
   if k in exist:return
   exist.add(k);M.append(mu*np.any(active[list(I)],axis=0).astype(np.int64)-active[t]);H.append(r);Q.append(['A',I,t,mu,r])
 for j in range(1,N):add((j,),0,1,W[j])
 # Seed all nonzero useful dual rows from exact earlier cert.
 for path in sorted(Path('.').glob('FMM-A2191-scan*-core17-full-lp-result.json')):
   z=json.load(path.open())
   if z.get('cap') is None:
    for I,t,mu,r,w in z['dual']:add(tuple(I),t,mu,r)
 # Prepopulate 2x2 substitutions of type diagonal and infinitesimal not all trivial.
 nav=sorted(range(1,N),key=lambda j:-W[j]);raw=set()
 for _ in range(a.count):
   X=rng.choice(nav[:360] if _%3 else nav)
   Y,Z,V=(rng.choice(nav[:590] if _%2 else nav)for i in range(3))
   if _%7==0:Z=0
   if _%7==1:V=X
   if _%7==2:Y,Z=Z,Y
   if _%7==3:V=X^Y^Z
   if _%7==4:Z=Y;V=X
   if _%7==5:Z=Y^X
   raw.add((X,Y,Z,V))
   if _%10==0:raw.add((X,0,Y,X))
 raw=sorted(raw);FR=np.array([criterion(tuple(R[x]for x in T),m,n,0)for T in raw],dtype=float)
 QX=np.array([[0 if not j else 0 for j in range(16)]for T in raw],dtype=np.uint16)
 for i in range(4):QX[:,1<<i:1<<(i+1)]=QX[:,:1<<i]^np.array([T[i]for T in raw],dtype=np.uint16)[:,None]
 print('square matrix rules scanned generated',len(raw),'ranks',np.bincount(FR.astype(int)).tolist(),flush=True)
 seen=set();history=[];prev=Fraction(0)
 for t in range(20):
   seconds=a.seconds-(time.monotonic()-begin)
   if seconds<3:break
   L=np.array(M,dtype=np.int64);V=np.array(H,dtype=np.int64)
   q=linprog(np.ones(N-1),A_ub=-L,b_ub=-V,bounds=(0,None),method='highs-ipm',options={'time_limit':min(30,seconds)})
   if q.status!=0:print('exit',q.status,q.message,flush=True);break
   w=np.asarray([math.floor(max(0,-v)*10**7)for v in q.ineqlin.marginals],dtype=np.int64);nu=int(w@V);de=int(max(w@L));z=Fraction(nu,de)
   print(t,len(Q),q.fun,str(z),flush=True);history.append([len(Q),q.fun,nu,de])
   if z>prev:
      S0=[list(U)+[int(v)]for U,v in zip(Q,w)if v]
      Path(f'FMM-A2192-{a.tag}-matrix-substitution-dual-result.json').write_text(json.dumps(dict(old=17,shape=d,history=history,dual=S0),indent=2)+'\n');prev=z
   if z>16:break
   f=fwht(np.insert(q.x,0,0.));scores=FR-(f[QX]*wal).sum(axis=1)/16
   ch=0
   for j in np.argsort(scores)[::-1]:
     if scores[j]<1.e-7:break
     I=raw[j]
     if I in seen:continue
     seen.add(I)
     vals=spec[np.array([1,2,4,8])@active[list(I)]]
     assert abs(float(vals@q.x)-(FR[j]-scores[j]))<1e-6
     M.append(vals);H.append(int(FR[j]));Q.append(['M',I,int(FR[j])]);ch+=1
     if ch>=140:break
   if not ch:print('none violated',flush=True);break

if __name__=='__main__':main()
