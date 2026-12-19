"""Exact long-mask optimization by generic-name orbit counting, fixed short mask.

Ordinary names may permute once 0,2,3,L and all named short rays
are fixed. Uniformity is verified from the complete signed inclusion-
exclusion requirement list before orbit counting is licensed.
"""
from collections import Counter,defaultdict
from functools import cache
from math import comb
from pathlib import Path
import time,json,sys

def run(data,seed,out):
 f=Path(data).open();a,b,c,n=map(int,f.readline().split());d=a//2;assert c==a+1
 seed=json.loads(Path(seed).read_text());Os=seed['order_short'];Ol=seed['order_long'];assert sorted(Os)==list(range(a))and sorted(Ol)==list(range(c))
 f.readline();f.readline();B=list(map(int,f.readline().split()));C=list(map(int,f.readline().split()))
 iB=[i for i,x in enumerate(B)if x];iC=[i for i,x in enumerate(C)if x];assert len(iB)<=1
 if iB:assert B[iB[0]]==sum(1<<j for j in iC)
 jC=C[iC[0]];assert all(C[i]==jC for i in iC)
 sc=tuple(Os[i]for i in range(a)if jC>>i&1);cols=sum(1<<i for i in sc);fixed={0,2,3,d-1}|{i%d for i in sc};free=tuple(i for i in range(d)if i not in fixed)
 special=sorted({0,2*d}|{i for i in fixed if i}|{d+i for i in fixed});assert len(special)+2*len(free)==c
 raw=Counter()
 for _ in range(n):
    B=list(map(int,f.readline().split()))[1:];C=list(map(int,f.readline().split()))[1:]
    mB=B[1]if iB and len(B)==2 and B[0]==iB[0]else 0
    mC=0 if any(j&~cols for j in C[1::2])else sum(1<<i for i in C[::2]);
    if mB:raw[mB]+=1
    if mC:raw[mC]+=1
    if mB and mC:raw[mB|mC]-=1
 def orbit(m):
    eps=sum(1<<j for j,i in enumerate(special)if m>>i&1)
    t=Counter(((m>>i)&1)|(((m>>(d+i))&1)<<1)for i in free)
    return eps,t[2],t[1],t[3]
 H=defaultdict(Counter)
 for m,x in raw.items():
    if x:H[orbit(m)][x]+=1
 L=[];g=len(free)
 for (s,u,l,both),mult in H.items():
    expected=comb(g,both)*comb(g-both,u)*comb(g-both-u,l)
    assert len(mult)==1 and sum(mult.values())==expected,((s,u,l,both),mult,expected)
    L.append((s,u,l,both,next(iter(mult))))
 print('balanced exact requirement orbits',len(L),'generic names',g,'special dims',len(special),'signed masks',sum(map(sum,[list(x.values())for x in H.values()])),flush=True)

 active_bits=0
 for s,*_ in L:active_bits|=s
 dims=[j for j in range(len(special))if active_bits>>j&1];inactive=[i for j,i in enumerate(special)if j not in dims]
 def compact(s):return sum(1<<l for l,j in enumerate(dims)if s>>j&1)
 special=[special[j]for j in dims];L=[(compact(s),u,l,both,w)for s,u,l,both,w in L]
 print('active special',len(special),'inactive special',len(inactive),flush=True)
 @cache
 def coeff(cu,cl,cb,u,l,z):
    if z>cb or u+z>cu+cb or l+z>cl+cb or u+l+z>cu+cl+cb:return 0
    return comb(cb,z)*sum(comb(cu,u-p)*comb(cl,l-q)*comb(cb-z,p)*comb(cb-z-p,q)
       for p in range(max(0,u-cu),min(u,cb-z)+1)for q in range(max(0,l-cl),min(l,cb-z-p)+1))

 if len(special)>=12:
    import numpy as np
    xs=np.arange(1<<len(special),dtype=np.int64);pc=np.bitwise_count(xs)
    req=np.array([ss for ss,*_ in L],dtype=np.int64);A=(xs[:,None]&req[None,:])==req[None,:];A=A.astype(np.int64)
    Z0=[(xs[pc==j],A[pc==j,:])for j in range(len(special)+1)]
 else:Z0=None
 q=len(iC);best=-1;winner=None;checked=0; opt=0
 for cu in range(g+1):
  for cl in range(g-cu+1):
   for cb in range(g-cu-cl+1):
    rem=q-cu-cl-2*cb
    if rem<0 or rem>len(special)+len(inactive):continue
    if Z0 is not None:
        Y=np.array([w*coeff(cu,cl,cb,u,l,both)for ss,u,l,both,w in L],dtype=np.int64)
        for p0 in range(max(0,rem-len(inactive)),min(rem,len(special))+1):
            X,A=Z0[p0]; scores=A@Y;unused=rem-p0;count=comb(len(inactive),unused);checked+=int(len(X))*count
            k=int(scores.argmax());z=int(scores[k])
            if z>best:best=z;winner=int(X[k]),cu,cl,cb,unused;opt=0
            if z==best:opt+=int(np.sum(scores==best))*count
        continue
    J=defaultdict(int)
    for s,u,l,both,w in L:J[s]+=w*coeff(cu,cl,cb,u,l,both)
    R=[0]*(1<<len(special));
    for s,z in J.items():R[s]=z
    for h in range(len(special)):
        x=1<<h
        for y in range(x,len(R),2*x):
            for i in range(y,y+x): R[i]+=R[i-x]
    for bits,score in enumerate(R):
        unused=rem-bits.bit_count()
        if not 0<=unused<=len(inactive):continue
        count=comb(len(inactive),unused);checked+=count
        if score>best:best=score;winner=bits,cu,cl,cb,unused;opt=0
        if score==best:opt+=count
 mask={i for j,i in enumerate(special)if winner[0]>>j&1}|set(inactive[:winner[-1]]);w0=0
 for j,k in enumerate(winner[1:4],1):
    for i in free[w0:w0+k]:
        if j&1:mask.add(d+i)
        if j&2:mask.add(i)
    w0+=k
 assert len(mask)==q and sum(x for m,x in raw.items()if not m&~sum(1<<i for i in mask))==best
 Ol=[];rest=iter(sorted(set(range(c))-mask));label=iter(sorted(mask));iC=set(iC)
 for i in range(c):Ol.append(next(label)if i in iC else next(rest))
 J=dict(rank=n-best,score=best,order_short=Os,order_long=Ol,scope='all canonical long subsets at the fixed short suffix; verified orbit multiplicities',short_columns=sc,profiles=checked,optimal_profiles=opt,requirements=len(L),generic=len(free),winner=winner)
 Path(out).write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run(*sys.argv[1:])
