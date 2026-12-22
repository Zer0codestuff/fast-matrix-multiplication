#!/usr/bin/env python3
"""Rank inequalities for coherent contractions of an actual F2 matrix-multiplication subtensor."""
import argparse,json,math,random,time,subprocess
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from fmm_a2190_core17_slice_cotangent_weight_lp import tensor,slices,wedge,row,trans,rank

def main():
 p=argparse.ArgumentParser();p.add_argument('--tag',default='scan0');p.add_argument('--seconds',type=int,default=125);p.add_argument('--seed',type=int,default=2191);p.add_argument('--method',default='highs-ipm');p.add_argument('--cap',type=int);a=p.parse_args()
 begin=time.monotonic();rng=random.Random(a.seed)
 J=next(x for x in json.load(open('FMM-A2146-open-direct-components-jobs.json'))if x['n']==17)
 d=tuple(J['d']);S,m,n=slices(tensor(J['terms']),d,1);N=1<<d[1]
 B=[0]
 for q in S:B.extend(x^q for x in B[:])
 R=[row(x,n,m)for x in B]; C=[trans(x,m,n)for x in R];W=[rank(x)for x in R]
 ip=f'FMM-A2191-{a.tag}-slices.txt';op=f'FMM-A2191-{a.tag}-normal-rank.bin'
 Path(ip).write_text(f'{N} {m} {n}\n'+'\n'.join(' '.join(map(str,x))for x in R)+'\n')
 subprocess.run(['./FMM-A2191-pencil-normal.bin',ip,op],check=True)
 F=iter(Path(op).read_bytes());active=np.asarray([[(i&j).bit_count()%2 for j in range(1,N)]for i in range(N)],dtype=np.uint8)
 P=[];S3=set();cap=Counter();imp=Counter()
 # Format (projected nonzero covectors, subtracted covector, multiplier, RHS).
 for x in range(1,N):
    for y in range(x+1,N):
        z=x^y
        if y>=z:continue
        X=(x,y,z);l=rank(R[x]+R[y]);r=rank(C[x]+C[y]);nr=next(F)
        assert max(W[x],W[y],W[z])<=nr<=min(l,r)
        old=max(l,r)+(l==r and W[x]+W[y]+W[z]!=2*l)
        k=max(old,l+r-nr);cap[k]+=1;imp[k-old]+=1;P.append((X,0,1,k))
        for t in X:P.append((X,t,2,l+r-W[t]))
        if a.cap is not None:P.append((X,0,-1,-(nr+2*a.cap-m-n)))
 assert next(F,None) is None
 print('pencils',dict(sorted(cap.items())),'gains',dict(imp),flush=True)
 items=sorted(range(1,N),key=lambda j:-W[j]);
 for i in range(7200):
    X=tuple(rng.sample(items[:530]if i%3 else items,3));x,y,z=X
    if x^y==z:continue
    V=tuple(sorted((x,y,z,x^y,x^z,y^z,x^y^z)))
    if V in S3:continue
    S3.add(V);C0=set()
    for k,j in enumerate(X):C0.update((u,k,v)for u in range(m)for v in range(n)if B[j]>>(u*n+v)&1)
    H=(wedge(C0,(m,3,n),1,1)+1)//2;P.append((V,0,1,H))
    l=rank(R[x]+R[y]+R[z]);r=rank(C[x]+C[y]+C[z])
    for t in V:P.append((V,t,2,l+r-W[t]))
 # Archive all metadata; input contains enough data for independent replay.
 cuts=[((j,),0,1,W[j])for j in range(1,N)]
 if a.cap is not None:cuts += [((j,),0,-1,-(W[j]+2*a.cap-m-n))for j in range(1,N)]
 
 # Reuse support of the exact uncapped dual as warm-start cuts.
 if a.cap is not None:
    z=json.load(open('FMM-A2191-scan1-core17-full-lp-result.json'))
    cuts += [(tuple(I),t,mu,r)for I,t,mu,r,w in z['dual'] if len(I)>1]
 exist={x[:3]for x in cuts};I0=np.array([list(x[0])+[0]*(7-len(x[0]))for x in P]);Ix=np.asarray([x[1]for x in P])
 rhs=np.asarray([x[3]for x in P],float);scale=np.asarray([(len(x[0])+1)//2 for x in P],float);mul=np.asarray([x[2]for x in P],float)
 out=Path(f'FMM-A2191-{a.tag}-core17-full-lp-result.json')
 history=[];best=Fraction(0)
 for it in range(24):
    rem=a.seconds-(time.monotonic()-begin)
    if rem<=0:break
    LL=np.asarray([mu*np.any(active[list(I)],axis=0).astype(np.int64)-active[t]for I,t,mu,r in cuts],dtype=np.int64)
    V=np.asarray([r for I,t,mu,r in cuts],dtype=np.int64)
    s=linprog(np.ones(N-1),A_ub=-LL,b_ub=-V,bounds=(0,None),method=a.method,
              options=dict(time_limit=min(rem,32)))
    if s.status!=0:print('LP status',s.status,s.message,flush=True);break
    weights=np.asarray([math.floor(max(0,-v)*10**7)for v in s.ineqlin.marginals],dtype=np.int64)
    den=int(max(weights@LL));num=int(weights@V);q=Fraction(num,den)
    print(it,len(cuts),'bound',float(s.fun),'exact',str(q),float(q),flush=True);history.append(dict(cuts=len(cuts),value=s.fun,rigorous=[num,den]))
    if q>best:
      best=q;S0=[[I,t,mu,r,int(w)]for (I,t,mu,r),w in zip(cuts,weights)if w]
      D=max(sum(w*(mu*any((u&x).bit_count()%2 for u in I)-((t&x).bit_count()%2))for I,t,mu,r,w in S0)for x in range(1,N))
      assert D==den and sum(r*w for I,t,mu,r,w in S0)==num
      out.write_text(json.dumps(dict(old=17,shape=d,runs=history,dual=S0,normal=imp,total_pencils=cap,n3=len(S3),cap=a.cap),indent=2)+'\n')
    if q>16:break
    w0=active@s.x;v=rhs-mul*np.sum(w0[I0],axis=1)/scale+w0[Ix];H=np.argsort(v)[::-1];ct=0
    for j in H:
      k=P[int(j)]
      if v[j]<1e-8:break
      if k[:3] not in exist:cuts.append(k);exist.add(k[:3]);ct+=1
      if ct>=192:break
    if not ct:break

if __name__=='__main__':
 from collections import Counter
 main()
