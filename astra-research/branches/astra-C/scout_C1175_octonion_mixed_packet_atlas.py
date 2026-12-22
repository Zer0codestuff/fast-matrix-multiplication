#!/usr/bin/env python3
"""Exact modular lower controls for small MIXED subsets of C1157 atomic packets."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import argparse,json,math
import numpy as np
from verify_C1157_octonion_rational_23_self_contained import target,A,D,F,fixed_exact,shifted,shift
P=1009

def outer(r):return np.einsum('i,j,k->ijk',*(np.array(q,dtype=np.int64) for q in r),optimize=False)

def atoms():
 dd=tuple(shift(a,d) for a,d in zip(A,D));at=[]
 for g in range(7):
    xx=shifted(A,g); vv=shifted(dd,g)
    at.append(sum(outer(tuple(vv[i] if i==k else xx[i] for i in range(3))) for k in range(3)))
 for g in range(7):at.append(outer(shifted(F,g)))
 for v,q in fixed_exact():at.append(v*outer(q))
 T=np.array([16*target(i,j,k) for i,j,k in product(range(8),repeat=3)]).reshape(8,8,8)
 assert np.array_equal(sum(at),T)
 return np.array(at)

def rank(M):
 M=M%P;d=0
 for j in range(M.shape[1]):
    z=np.flatnonzero(M[d:,j]);
    if not z.size:continue
    i=d+int(z[0]);
    if i!=d:M[[i,d]]=M[[d,i]]
    a=pow(int(M[d,j]),-1,P);
    M[d+1:,j:]=(M[d+1:,j:]-((a*M[d+1:,j])%P)[:,None]*M[d,j:])%P
    d+=1
    if d==M.shape[0]:break
 return d

def mrec(T,axes,p,d,Z):
 M=np.einsum('ai,ijk->ajk',Z,T.transpose(axes),optimize=False); X=[]
 Ss=list(combinations(range(d),p));Ts=list(combinations(range(d),p+1)); rr=0
 K=np.zeros((len(Ts),8,len(Ss),8),dtype=np.int64)
 for h,S in enumerate(Ss):
    for i in range(d):
        if i not in S:
            r=Ts.index(tuple(sorted((*S,i)))); sg=(-1)**sum(x<i for x in S)
            K[r,:,h,:]=sg*M[i].T
 return K.reshape(len(Ts)*8,len(Ss)*8)

def orbit(m):
 a=m&127;b=(m>>7)&127;c=m&(~16383)
 for _ in range(6):
    a=((a<<1)&127)|(a>>6);b=((b<<1)&127)|(b>>6)
    yield c|a|(b<<7)

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--max-budget',type=int,default=10);a=pa.parse_args()
 at=atoms();rng=np.random.default_rng(1175);PA=[]
 for i,d,p in product(range(3),(3,5,7),(0,)):
    p=(d-1)//2;ax=(i,(i+1)%3,(i+2)%3)
    for rep in range(2):
        Z=rng.integers(-2,3,(d,8));K=np.array([mrec(T,ax,p,d,Z) for T in at]); PA.append((d,p,i,rep,K,math.comb(d-1,p)))
 nct=Counter();active=[];g=0
 for b in range(1,a.max_budget+1):
    for m in range(1,1<<16):
        j=m&127;f=m>>7;wt=2*j.bit_count()+f.bit_count();
        if wt!=b or not j or not f or m>min(orbit(m)):continue
        idx=np.array([i for i in range(16) if (m>>i)&1]);T=at[idx].sum(axis=0)
        nct[b,'seen']+=1
        fl=[rank(T.transpose((i,(i+1)%3,(i+2)%3)).reshape(8,64)) for i in range(3)]
        if max(fl)>=b:nct[b,'flat']+=1;continue
        best=max(fl);done=False
        for d,p,i,rep,K,one in sorted(PA,key=lambda z:(z[0],z[3],z[2])):
            aa,bb=fl[(i+1)%3],fl[(i+2)%3];UB=min(aa*math.comb(d,p),bb*math.comb(d,p+1));
            if UB<((b-1)*one+1) or d>2*b:continue
            v=rank(K[idx].sum(axis=0));best=max(best,(v+one-1)//one)
            if best>=b:done=True;break
        if done:nct[b,'koszul']+=1;continue
        nct[b,'unknown']+=1;active.append(dict(budget=b,atoms=list(map(int,idx)),flats=fl,lower=best,mask=m))
    print(b,{k:nct[b,k] for k in ('seen','flat','koszul','unknown')},flush=True)
    Path('C-FMM-1175-MIXED-PACKET-ATLAS.json').write_text(json.dumps(dict(max_budget=b,counts=[(*k,v) for k,v in sorted(nct.items())],unresolved=active),indent=2)+'\n')
