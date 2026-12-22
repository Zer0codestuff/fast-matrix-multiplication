#!/usr/bin/env python3
"""Try positive-t, non-isotopy row shears (g_X(0)=I) on the whole F757 tape."""
import sys
import json
from itertools import product
from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from math import gcd
from fractions import Fraction
import numpy as np
with redirect_stdout(StringIO()):
 import fmm_C992_width6_gauge_invariant_barrier as S

p=int(sys.argv[1]) if len(sys.argv)>1 else 7
cap=int(sys.argv[2]) if len(sys.argv)>2 else 40
DIMS=(12,4,12)
X=S.X19
LP=[[min(e for i,e in X[j][k])for k in range(3)] for j in range(19)]
def index(k,i):
    a,b=divmod(i,10)
    return 2*(a-1)+b-1
# Trim any factor entries whose use alone exceeds total Laurent degree zero.
MF=[]; V0=[]
for j in range(19):
    factors=[]
    for k in range(3):
        m=-sum(LP[j][l] for l in range(3) if l!=k)
        factors.append({(index(k,i),e):v for (i,e),v in X[j][k].items() if e<=m})
    MF.append(factors)
    V0.append([[(ix,e,S.vp(v,p))for (ix,e),v in Fx.items()]for Fx in factors])

def limits(w,v,u,m):
    scores=[]; lows=[];tops=[]
    for j in range(19):
        sv=[];lo=[];hi=[]
        for k in range(3):
            off=((w,v),(v,u),(u,w))[k]
            z=[]
            for ix,e,val in V0[j][k]:
                a,b=divmod(ix,2)
                if k==2:a,b=b,a
                z.append((e, val+off[0][a]-off[1][b]+m*e))
            lo.append(min(x for e,x in z));hi.append(min(x for e,x in z if e==LP[j][k]))
        scores.append(sum(lo));lows.append(lo);tops.append(hi)
    return sum(max(0,-v) for v in scores),scores,lows,tops

def normalize(w,v,u,m):
    Y=[]
    for j in range(19):
        Z=[]
        for k in range(3):
            off=((w,v),(v,u),(u,w))[k]
            F={}
            for (ix,e),c in MF[j][k].items():
                a,b=divmod(ix,2)
                if k==2:a,b=b,a
                F[ix,e]=c*Fraction(p)**(off[0][a]-off[1][b]+m*e)
            Z.append(F)
        Y.append(Z)
    return Y

def solve(A,B,mod):
    A=A.copy();B=B.copy()
    m,n=A.shape;c=B.shape[1];r=0;perm=list(range(n));pv=[]
    while r<m and r<n:
        T=A[r:,r:]
        avail=T!=0
        if not avail.any():break
        q=1
        while not ((T% (q*p))!=0).any():q*=p
        i,j=np.argwhere((T%(q*p))!=0)[0]; i=int(i+r);j=int(j+r)
        if i!=r:
            A[[r,i]]=A[[i,r]];B[[r,i]]=B[[i,r]]
        if j!=r:
            A[:,[r,j]]=A[:,[j,r]]
            perm[r],perm[j]=perm[j],perm[r]
        mul=pow(int(A[r,r])//q,-1,mod)
        A[r]=(A[r]*mul)%mod;B[r]=(B[r]*mul)%mod
        assert A[r,r]==q
        if any(B[r]%q):return None
        quot=A[r+1:,r]//q
        assert (A[r+1:,r]%q==0).all()
        A[r+1:]=(A[r+1:]-quot[:,None]*A[r,None])%mod
        B[r+1:]=(B[r+1:]-quot[:,None]*B[r,None])%mod
        r+=1;pv.append(q)
    if B[r:].any():return None
    W=np.zeros((n,c),dtype=np.int64)
    for i in reversed(range(r)):
        vec=(B[i]-A[i,i+1:]@W[i+1:])%mod
        if any(vec%pv[i]):return None
        W[i]=vec//pv[i]
    V=np.zeros_like(W)
    V[perm,:]=W
    return V

def tryshear(Y,k,h,K):
    dim=DIMS[k]; rows=[]; rhs=[]
    scaled=[{i:c*Fraction(p)**(-h[j]) for i,c in Y[j][k].items()} for j in range(19)]
    P=max(0,-min(S.vp(c,p)for FF in scaled for c in FF.values()))
    if P+K==0:return {}
    mod=p**(P+K)
    if mod>100_000_000:return None
    at={}
    for j,F in enumerate(scaled):
        for (i,e),f in F.items():
            f=f*p**P
            assert gcd(f.denominator,p)==1
            q=(f.numerator*pow(f.denominator,-1,mod))%mod
            if q:at[j,i,e]=q
    L=max(-sum(x)for x in LP)
    for j in range(19):
        e0=LP[j][k];e1=-sum(LP[j][l] for l in range(3)if l!=k)
        for e in range(e0,e1+1):
            rows.append([at.get((j,i,e-s),0)for s in range(1,L+1)for i in range(dim)])
            rhs.append([(-at.get((j,i,e),0)*pow(p,K,mod))%mod for i in range(dim)])
    A=np.asarray(rows,dtype=np.int64);B=np.asarray(rhs,dtype=np.int64)
    X=solve(A,B,mod)
    if X is None:return None
    assert (A@X%mod==B).all()
    return {(r,i,j):Fraction(int(c),p**K) for h,row in enumerate(X) for j,c in enumerate(row)if c
                               for r,i in [divmod(h,dim)]}

def apply(Y,S0):
    Z=[]
    for q in range(19):
        W=[]
        for k,F in enumerate(Y[q]):
            e1=-sum(LP[q][l] for l in range(3)if l!=k)
            o=defaultdict(Fraction,F)
            for (s,i,j),c in S0[k].items():
                for (u,e),v in F.items():
                    if u==i and e+s+1<=e1:o[j,e+s+1]+=c*v
            W.append({x:v for x,v in o.items()if v})
        Z.append(W)
    return Z

cand=[]
for m in (-1,0,1,-2):
    for wu in product((-1,0,1),repeat=7):
        w=(0,)+wu[:5];v=(0,wu[5]);u=(0,wu[6])
        a,s,l,h=limits(w,v,u,m)
        if min(map(sum,h))>=0:
            cand.append((a,w,v,u,m,s,l,h))
cand.sort(key=lambda t:(t[0],sum(map(abs,t[1])),abs(t[4]),t[1],t[2],t[3]))
print("p=%d leading feasible %d; best deficits:"%(p,len(cand)),[t[0]for t in cand[:10]],flush=True)
las=None
for count,c in enumerate(cand[:cap]):
    a,w,v,u,m,s,l,h=c
    if a!=las:
        print("candidate",count,"deficit",a,"gauge",w,v,u,m,"bad",[(i+1,x)for i,x in enumerate(s)if x<0],flush=True);las=a
    Y=normalize(w,v,u,m)
    paths=[]
    targets=[[l[j][:]for j in range(19)]]
    # Enumerate assignments of unit valuation deficits across modes, capped.
    for j in range(19):
        gap=-s[j]
        if gap<=0:continue
        ways=[]
        for s0 in range(gap+1):
            for s1 in range(gap+1-s0):
                inc=[s0,s1,gap-s0-s1]
                if all(l[j][k]+inc[k]<=h[j][k]for k in range(3)):ways.append(inc)
        new=[]
        for pfx in targets:
            for inc in ways:
                x=[row[:]for row in pfx]
                x[j]=[l[j][k]+inc[k]for k in range(3)]
                new.append(x)
        if len(new)>300:
            new.sort(key=lambda z:sum(sum(l[j][k]<z[j][k]for k in range(3))for j in range(19)))
        targets=new[:300]
    C={}
    for goal in targets:
        arr=[];ok=True
        for k in range(3):
            z=tuple(hh[k]for hh in goal)
            tag=(k,z)
            if tag not in C:
                uplift=any(z[j]>l[j][k]for j in range(19))
                if not uplift:C[tag]={}
                else:
                    C[tag]=None
                    for K in range(4):
                        s0=tryshear(Y,k,z,K)
                        if s0 is not None:C[tag]=s0;break
            ans=C[tag]
            if ans is None:ok=False;break
            arr.append(ans)
        if ok:
            ZZ=apply(Y,arr)
            vv=[sum(min(S.vp(x,p)for x in F.values())for F in q)for q in ZZ]
            if min(vv)<0:print("replay bad",vv,flush=True);continue
            shape=[tuple({(10*(idx//2+1)+(idx%2+1),e):x for (idx,e),x in F.items()}for F in q)for q in ZZ]
            from F757_verify_width6_geometric_upper19 import verify
            verify(shape,(6,2,2))
            with open("C-FMM-993-width6-p%d-integral-positive-gauge.json"%p,"w")as f:
                json.dump({"initial":[w,v,u,m],"gauge":[[(r,i,j,str(c)) for (r,i,j),c in x.items()]for x in arr],"data":[[{str(k):str(v)for k,v in M.items()}for M in q]for q in shape]},f,indent=2)
            print("FOUND",p,count,len(targets),vv,flush=True)
            raise SystemExit
print("NO HIT IN SCOPE",p,cap,flush=True)
