"""Exact same-pair-span rebasings of the original nine dirty summands."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import defaultdict, Counter
from pathlib import Path
import math,json,sys
import numpy as np
from sympy import Matrix
from packet_18_saturated_segre_lifts import P,smith
from invariant_gauge import val3
B=[[] for _ in range(3)]
for j in range(len(P.ids)):
    for ax in range(3):B[ax].append(tuple(int(x) for x in (P.PW[ax]@np.asarray(P.R[ax][j],dtype=np.int64))))
r=len(P.ids);na,nb,nc=P.ZZ.shape;assert r==9
AC=[tuple(a*c for a,c in product(B[0][j],B[2][j])) for j in range(r)]
assert Matrix(AC).rank()==r
W=[tuple(w*z for z in B[1][k]) for k,(w,F) in enumerate(P.T[j] for j in P.ids)]
assert all(any(w) and any(t.denominator>1 for t in w) for w in W)

def minspace(K,p):
    return int(Matrix(K).rank())

def primitive(t):
    m=math.lcm(*(x.denominator for x in t))
    v=[int(x*m) for x in t];g=math.gcd(*v)
    if not g:return tuple(v),Q(0)
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v),Q(g,m)

def normalize(c,m):
    r0=next((k for k in range(len(m)) if m[k]),None)
    if r0 is None:return
    i,j=divmod(r0,nc)
    a=tuple(m[k*nc+j] for k in range(na));b=tuple(m[i*nc+k] for k in range(nc));v=m[r0]
    if any(x*y!=z*v for z,(x,y) in zip(m,product(a,b))):return
    a,aa=primitive(a);b,bb=primitive(b)
    factor=aa*bb/v
    return tuple(t/factor for t in c),a,b

def det2(A,j,k):
    u,v=A[j],A[k];i=next(q for q in range(len(u)) if u[q] or v[q])
    for j in range(i+1,len(u)):
        x=u[i]*v[j]-u[j]*v[i]
        if x:return i,j,x
    return None

def rank1_candidates(lim):
    found={}
    def add(J,t,why):
        if not any(t):return
        c=[Q(0)]*r
        for j,q in zip(J,t):c[j]=Q(q)
        p=tuple(c)
        d=next(x for x in p if x)
        p=tuple(q/d for q in p)
        if p in found:return
        m=tuple(sum(x*AC[j][k] for j,x in enumerate(p) if x) for k in range(na*nc))
        t=normalize(p,m)
        if t:found[p]=(*t,why)
    for k in range(r):add([k],[1],'old')
    h=[q for q in range(-lim,lim+1) if q]
    for n in (2,3,4):
      for U in combinations(range(r),n):
        rankA=minspace([B[0][i] for i in U],0);rankC=minspace([B[2][i] for i in U],0)
        if rankA+rankC>n+1:continue
        if rankA==1 or rankC==1:
            for t in product(h,repeat=n-1):add(U,(1,*t),'all-shared')
            continue
        if rankA==rankC==2:
            u0=next((det2(B[0],j,k) for j,k in combinations(U,2) if det2(B[0],j,k)))
            v0=next((det2(B[2],j,k) for j,k in combinations(U,2) if det2(B[2],j,k)))
            M=[Matrix(2,2,lambda j,k:B[0][i][u0[j]]*B[2][i][v0[k]]) for i in U]
            for t in product(h,repeat=n-2):
                q=(1,*t);F=sum((a*X for a,X in zip(q,M)),Matrix.zeros(2));u=F.det();v=(F+M[-1]).det()-u
                if v and u:add(U,(*q,-Q(u)/Q(v)),'exact-conic')
                if not(v or u):
                    for z in h:add(U,(*q,z),'conic-family')
            continue
        if n==4 and {rankA,rankC}=={2,3}:
            for q in product(h,repeat=n-1):add(U,(1,*q),'small-2x3')
    return list(found.values())

def score(V):
    ok=True;val=[]
    for b in V:
        if not any(b):val.append(0);continue
        val.append(min(val3(x) for x in b if x))
        for x in b:
            d=x.denominator
            while d%3==0:d//=3
            if d!=1:ok=False;break
    return (sum(x<0 for x in val),-sum(min(0,x) for x in val),not ok)

def move(V,j,c):
    out=[]
    for i,b in enumerate(V):
        if i==j:out.append(tuple(x/c[j] for x in V[j]))
        else:out.append(tuple(x-c[i]*y/c[j] for x,y in zip(b,V[j])))
    return out

if __name__=='__main__':
    lim=int(sys.argv[1]) if len(sys.argv)>1 else 4
    L=rank1_candidates(lim);M=[(c,a,b,w) for c,a,b,w in L if w!='old']
    hist=Counter();record=score(W);good=[];allint=[]
    for c,a,b,p in M:
        for j,x in enumerate(c):
            if not x:continue
            R=move(W,j,c);s=score(R);hist[(s,p)]+=1
            if not s[-1]:allint.append((s,j,c))
            if s[:2]<record[:2] and not s[-1]:
                r0=dict(score=s,old_index=j,original_id=P.ids[j],pair_coeff=[str(t) for t in c],a=a,c=b,
                        weights_and_B=[list(map(str,v)) for v in R],season=p)
                good.append(r0);print('improved',r0,flush=True)
    obj=dict(original_score=record,profile_hist={str(k):v for k,v in hist.items()},candidate_pairs=len(L),best=good,
        admissible=len(allint))
    Path('packet_18_fixedspan_pair_moves_result.json').write_text(json.dumps(obj,indent=2)+'\n')
    print(obj,flush=True)
