#!/usr/bin/env python3
"""Numerical proposal search, followed by exact coefficient audit, for actual compact 6³ packets."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import argparse,json,math,time
import numpy as np
from scipy.linalg import lstsq

def canonical(X):
    A=[x.copy()for x in X]
    scale=[np.linalg.norm(z,axis=0).clip(1e-125,1e125)for z in A]
    h=np.cbrt(scale[0]*scale[1]*scale[2])
    return [z*(h/w)for z,w in zip(A,scale)]

def exact(A,F,d):
    T={}
    for t in F:
        for i,j,k in product(*[[(i,v)for i,v in enumerate(B)if v]for B in t]):
           w=(i[0],j[0],k[0]);T[w]=T.get(w,Q(0))+i[1]*j[1]*k[1]
    T={i:v for i,v in T.items()if v}
    A=[a.copy()for a in A]
    for j in range(A[0].shape[1]):
       for h in (0,1):
            o=A[h][np.argmax(abs(A[h][:,j])),j]
            if not o:return
            A[h][:,j]/=o;A[2][:,j]*=o
    for z in (2,4,8,16,24,64,256,1024,4096):
      E=[[[Q(v).limit_denominator(z)for v in A0[:,j]]for A0 in A]for j in range(A[0].shape[1])]
      Z={}
      for t in E:
        for i,j,k in product(*[[(i,v)for i,v in enumerate(B)if v]for B in t]):
           w=(i[0],j[0],k[0]);Z[w]=Z.get(w,Q(0))+i[1]*j[1]*k[1]
      if T=={i:v for i,v in Z.items()if v}:return E

def loadpath(path):
    z=json.load(path.open())
    if not all(h in z for h in 'uvw'):return
    try:return [np.asarray([[float(Q(x))for x in v]for v in z[h]]).T for h in 'uvw']
    except (TypeError,ValueError):return

def run(X,TT,steps,cut,begin,timeout):
    last=100000.;bad=0;z=100000.
    for i in range(steps):
        for h in range(3):
           a,b=(h+1)%3,(h+2)%3
           H=np.einsum('ir,jr->ijr',X[a],X[b]).reshape(-1,X[a].shape[1])
           X[h]=lstsq(H,TT[h].T,lapack_driver='gelsy',cond=1e-13,check_finite=False)[0].T
        if i%10==0 or i+1==steps:
           X=canonical(X)
           z=float(np.linalg.norm(TT[0]-(X[0]@np.einsum('ir,jr->ijr',X[1],X[2]).reshape(-1,X[0].shape[1]).T)))
           if z<1e-9 or time.monotonic()-begin>timeout:return X,z,i
           if z>=last*(1-1.e-6):bad+=1
           else:bad=0
           if bad>=5:return X,z,i
           if i>=170 and z>cut:return X,z,i
           last=z
    return X,z,i

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=125);p.add_argument('--size',type=int,default=17);p.add_argument('--tag',default='scan0');a=p.parse_args()
 begin=time.monotonic();rng=np.random.default_rng(2197+a.size)
 J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==a.size)
 d=J['dims'];F=[[[Q(x)for x in b]for b in t]for t in J['terms']]
 X=[np.array([[float(x)for x in t[h]]for t in F]).T for h in range(3)]
 T=np.einsum('ir,jr,kr->ijk',*X,optimize=True)
 TT=[np.transpose(T,tuple((h+k)%3 for k in range(3))).reshape(d[h],-1)for h in range(3)]
 alt=Path('.').glob('FMM-A2177-*r17-exact-*.json') if a.size==17 else Path('.').glob('FMM-A2166-*-r22-verified-Q.json')
 seeds=[('native',X)]
 for p in list(sorted(alt))[::3]:
    Y=loadpath(p)
    if Y is not None and [len(y)for y in Y]==d and np.linalg.norm(np.einsum('ir,jr,kr->ijk',*Y,optimize=True)-T)<1e-9:
        seeds.append((p.name,canonical(Y)))
 b=np.linalg.norm(T);best=b;tries=0;H=[];top=[]
 print('exact-source checked seeds',len(seeds),'target norm',b,flush=True)
 for k in range(1700):
    if time.monotonic()-begin>a.seconds:break
    j=k%len(seeds);j0,Y=seeds[j];r=Y[0].shape[1];r0=a.size-1
    I=list(range(r));drop=(k//len(seeds))%r
    I.remove(drop);X0=[v[:,I].copy()for v in Y]
    if k%4==0:
       ids=[t for t in range(r)if t!=drop];i0=sorted(ids,key=lambda i:-sum(abs(float(v[:,i]@v[:,drop]))for v in Y))[0]
       for h in (k%3,):X0[h][:,I.index(i0)]+=Y[h][:,drop]
    m=(0,0.008,0.025,0.07,0.15,0.3)[min(5,k//(4*len(seeds)))]
    for h in range(3):X0[h]+=m*rng.normal(size=X0[h].shape)
    if k%23==22 and k>=len(seeds):X0=[rng.normal(size=(t,r0))for t in d]
    X1,err,cycles=run(X0,TT,900,max(best*1.3,1e-6),begin,a.seconds);tries+=1
    H.append([j,drop,err,cycles]);top.append((err,k,X1));top=sorted(top,key=lambda z:z[0])[:12]
    if err+1.e-12<best:
       best=err;print('best',k,j0,drop,err,cycles,flush=True)
    if err<1.e-8 and (W:=exact(X1,F,d)):
        Path(f'FMM-A2197-{a.tag}-compact{a.size}-SHORTENED-EXACT.json').write_text(json.dumps(dict(n=d,m=r0,**{h:[[str(v)for v in t[i]]for t in W]for i,h in enumerate('uvw')}),indent=2)+'\n')
        print('exact shortening',r0,flush=True);break
 out=dict(kept_seed=[p for p,x in seeds],tries=tries,best_approximate=best,runs=H,top=[[z,k,[x.tolist()for x in t]]for z,k,t in top])
 Path(f'FMM-A2197-{a.tag}-compact{a.size}-constructive-pilot-result.json').write_text(json.dumps(out,indent=2)+'\n')
 print('finished',tries,'best approximate',best,flush=True)
if __name__=='__main__':main()
