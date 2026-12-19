"""Outer restricted-tensor lower bounds constrain channel count labels under any gauge."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from time import perf_counter
from functools import lru_cache as memo
import json,sys
import numpy as np
from flint import fmpq_mat
from scipy.optimize import Bounds, LinearConstraint, milp
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent
def run(r,capdim,a,b,c,table=None):
    tm=perf_counter();f='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json';q=(2,4,7)
    R=next(v for v in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if v.get('file')==f)
    U=outer_read(q,R);D=defaultdict(list)
    for i,T in enumerate(U):
       v=[F(str(w))for w in T[0]];z=next(x for x in v if x)
       D[tuple(str(x/z)for x in v)].append(i)
    V=list(D);assert len(V)==23 and all(len(O)==2 for O in D.values())
    def reduce(A):
        Z,n=fmpq_mat(list(A)).rref()
        d=tuple(tuple(str(Z[i,j])for j in range(8))for i in range(n))
        return d
    def annih(A):
        if not A:return np.eye(8,dtype=np.int64).astype(object)
        d=len(A);pivot=[next(j for j,v in enumerate(w)if v!='0')for w in A]
        free=[j for j in range(8)if j not in pivot]
        Q=np.zeros((len(free),8),dtype=object)
        for i,k in enumerate(free):
           Q[i,k]=F(1)
           for j,v in enumerate(pivot):Q[i,v]=-F(A[j][k])
        return Q
    def rowrank(Q):
        return fmpq_mat([[str(v)for v in w]for w in Q]).rank()
    def lives(A):
        if not A:return (1<<23)-1
        piv=[next(j for j,v in enumerate(w)if v!='0')for w in A]
        R=np.array([[F(v)for v in w]for w in A],dtype=object)
        X=np.array([[F(v)for v in w]for w in V],dtype=object)
        M=X-X[:,piv]@R
        return sum(1<<j for j,w in enumerate(M)if any(w))
    # Yang v3, Shitov for s=2; s=1 is flattening.
    global0=[0,8,14,20,25,31,37,43][r]
    def bound(A):
       Q=annih(A);n=len(Q)
       rows=Q.reshape(2*n,4).tolist()
       cols=Q.reshape(n,2,4).transpose(0,2,1).reshape(4*n,2).tolist()
       return max(n,r*rowrank(rows),r*rowrank(cols))
    ans={};Q0=[()];seen={()}
    for d in range(capdim+1):
       C=[]
       for X in Q0:
          b0=bound(X);g=lives(X)
          if (X and b0)or not X:ans[g]=max(ans.get(g,0),b0 if X else global0)
          if d==capdim:continue
          for j,t in enumerate(V):
              if not (g>>j&1):continue
              Y=reduce((*X,t))
              if Y not in seen:C.append(Y);seen.add(Y)
       print('dimension',d,'this',len(Q0),'states',len(seen),'constraints',len(ans),'sec',perf_counter()-tm,flush=True)
       Q0=C
    # Row projection (one output row), plus linearly restricted inner axis,
    # yields genuine (1,k,r) exact rank kr instead of generic flatten estimates.
    for u,v in ((1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(2,-1),(1,-2)):
       M=[]
       for X in V:
          x=list(map(F,X));M.append(tuple(str(u*x[i]+v*x[4+i])for i in range(4)))
       S=[()];Q1={()}
       for W in S:
          if W:
              Z,d=fmpq_mat(list(W)).rref()
              pp=[next(j for j in range(4)if Z[i,j])for i in range(d)]
              F0=np.array([[F(str(Z[i,j]))for j in range(4)]for i in range(d)],dtype=object)
              A0=np.array([[F(z)for z in O]for O in M],dtype=object)
              B0=A0-A0[:,pp]@F0;g=sum(1<<i for i,R in enumerate(B0)if any(R))
          else:d=0;g=sum(1<<i for i,R in enumerate(M)if any(F(x)for x in R))
          if d>=4:continue
          ans[g]=max(ans.get(g,0),r*(4-d))
          if d>=3:continue
          for i,w in enumerate(M):
             if not (g>>i&1):continue
             Z,d0=fmpq_mat([*W,w]).rref();T=tuple(tuple(str(Z[i,j])for j in range(4))for i in range(d0))
             if T not in Q1:S.append(T);Q1.add(T)
    (p/f'F30-CHANNEL-LOWER-r{r}-codim{capdim}-inequalities.json').write_text(json.dumps(dict(r=r,max_subspace_rank=capdim,groups=list(D.values()),constraints=sorted(ans.items())), separators=(',',':'))+'\n')
    if __import__('os').environ.get('F30_MASK_ONLY')=='1':return
    if table is None:
       table=str(p.parent/'astra-D'/'audit_E_F12_homogeneous_cap96.txt')
    K=[(i,j,k)for i in range(1,97)for j in range(i,97)for k in range(j,97)]
    D0=dict(zip(K,map(int,open(table).read().split()),strict=True))
    price=tuple(D0[tuple(sorted((a,b,2*c+i)))]for i in (0,1,2))
    arr=[];rhs=[]
    for m,s in ans.items():
       w=[(m>>i)&1 for i in range(23)]
       arr.append([*w,*(2*x for x in w)]);rhs.append(s)
    n0=len(arr)
    for i in range(23):
       w=[0]*46;w[i]=w[i+23]=1;arr.append(w);rhs.append(0)
    ans2=milp([price[1]-price[0]]*23+[price[2]-price[0]]*23, integrality=np.ones(46), bounds=Bounds(0,1),
              constraints=LinearConstraint(np.array(arr,dtype=np.float64), rhs, [np.inf]*n0+[1]*23),options={'time_limit':90})
    D1=dict(r=r,aux=(a,b,c),output=(2*a,4*b,7*c+r),prices=price,capdim=capdim,
            constraints=n0,state=ans2.status,dual=ans2.mip_dual_bound if hasattr(ans2,'mip_dual_bound') else None,
            obj=ans2.fun,profile=(list(np.rint(ans2.x[:23])+2*np.rint(ans2.x[23:]))if ans2.x is not None else None),base_time=perf_counter()-tm)
    if ans2.status==0:D1['total']=23*price[0]+round(ans2.fun)
    (p/f'F30-CHANNEL-LOWER-r{r}-{a}x{b}x{c}-codim{capdim}.json').write_text(json.dumps(D1,indent=2)+'\n');print(D1,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
