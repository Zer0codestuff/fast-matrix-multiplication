#!/usr/bin/env python3
'''Certified dual weight lower bound from actual projected tensor slices (specific core17).'''
from pathlib import Path
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as Q
import argparse,json,math,random,time
import numpy as np
import scipy.optimize as opt
from fmm_a2018_KW25_binary_full_shell import tensor,slices,wedge
from fmm_a1992_KW_rank153_F2_mod4_audit import rank


def row(x,n,m):return tuple((x>>(n*i))&((1<<n)-1)for i in range(m))
def trans(T,m,n):return tuple(sum((x>>j&1)<<i for i,x in enumerate(T))for j in range(n))

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic();rng=random.Random(2190)
 J=next(x for x in json.load(open('FMM-A2146-open-direct-components-jobs.json'))if x['n']==17);d=tuple(J['d']);assert d==(12,10,12);T=tensor(J['terms']);S,m,n=slices(T,d,1);N=1<<d[1]
 B=[0]
 for q in S:B.extend(x^q for x in B[:])
 R=[row(x,n,m)for x in B];C=[trans(r,m,n)for r in R];W=[rank(x)for x in R];
 active=np.asarray([[(i&j).bit_count()%2 for j in range(1,N)]for i in range(N)],dtype=np.uint8)
 cuts=[((i,),W[i])for i in range(1,N)];cset=set(x[0]for x in cuts)
 P=[]
 for x in range(1,N):
    for y in range(x+1,N):
        z=x^y
        if y>=z:continue
        a=rank(R[x]+R[y]);b=rank(C[x]+C[y]);k=max(a,b);
        if a==b and W[x]+W[y]+W[z]!=2*k:k+=1
        P.append(((x,y,z),k));
 print('all pencil cuts',len(P),'max',max(z for I,z in P),flush=True)
 # Add a sample of exact three-dimensional Koszul restrictions. High
 # slices improve numerical pressure but cannot affect certificate validity.
 S3=set();items=sorted(range(1,N),key=lambda j:-W[j]);
 for i in range(5500):
    x,y,z=rng.sample(items[:530]if i%3 else items,3);
    if x^y==z:continue
    J0=tuple(sorted((x,y,z,x^y,x^z,y^z,x^y^z)))
    if J0 in S3:continue
    S3.add(J0);C0=set()
    for k,j in enumerate((x,y,z)):
        C0.update((u,k,v)for u in range(m)for v in range(n)if B[j]>>(u*n+v)&1)
    t0=wedge(C0,(m,3,n),1,1);H=(t0+1)//2;P.append((J0,H))
 U=np.asarray([-1 for i in range(N-1)],float);I0=np.array([list(x[0])+[0]*(7-len(x[0]))for x in P]);rhs=np.array([x[1]for x in P],float);scale=np.asarray([(len(x[0])+1)//2 for x in P],float)
 O=[];sol=None
 for it in range(12):
    if time.monotonic()-u>Q0.seconds:break
    L=np.asarray([np.any(active[list(I)],axis=0)for I,r in cuts],dtype=float);V=np.array([r for I,r in cuts],float);R0=opt.linprog(-U,A_ub=-L,b_ub=-V,bounds=(0,None),method='highs',options=dict(time_limit=12));
    if R0.status!=0:print('LP status',R0.status,R0.message,flush=True);break
    raw=[math.floor(max(0,-v)*10**7)for v in R0.ineqlin.marginals];raw=np.array(raw,dtype=np.int64);N1=int(max(raw@L));num=int(raw@V);q=Q(num,N1);print('round',it,'cuts',len(cuts),'bound',float(R0.fun),'exact rational',str(q),float(q),flush=True);O.append(dict(cuts=len(cuts),value=R0.fun,rigorous=[num,N1]))
    if q>16:
        sol=[[I,r,int(w)]for (I,r),w in zip(cuts,raw)if w];break
    w0=active@R0.x;v=rhs-np.sum(w0[I0],axis=1)/scale;H=np.argsort(v)[::-1];new=0
    for j in H:
        k,zz=P[int(j)]
        if v[j]<1e-8:break
        if k not in cset:cuts.append((k,zz));cset.add(k);new+=1
        if new>=96:break
    if not new:
        sol=[[I,r,int(w)]for (I,r),w in zip(cuts,raw)if w];break
 if sol:
    # Re-evaluate the exact integral dual capacity independently of LP.
    D=max(sum(w for I,r,w in sol if any((u&x).bit_count()%2 for u in I))for x in range(1,N));assert D==O[-1]['rigorous'][1]
 Path(f'FMM-A2190-{Q0.tag}-core17-slice-weight-dual-result.json').write_text(json.dumps(dict(old=17,shape=d,runs=O,dual=sol,n_pencils=len(P),n_3D=len(S3)),indent=2)+'\n')
if __name__=='__main__':main()
