"""Frozen-price exact dual on literal directed staircase colour categories."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from math import comb,floor
from collections import defaultdict
import json,time,sys
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
from regroup_E35_band_matched import leaves
from replay_E35_nested_biflag import crossprice

def layout(m):
    n=2*m+2;hi=2*m;z=hi+1
    bad={(i,i)for i in range(2*m)}
    for i in range(m):
        for j in (*range(i+1,m),hi):
            H=(j,m+j)if j<m else (hi,)
            bad.update((i,k)for k in H);bad.update((k,m+i)for k in H)
    return n,bad
def sub(a):
    s=a
    while s:
        yield s
        s=(s-1)&a
def which(a):return tuple(j for j in range(a.bit_length())if a>>j&1)

@lru_cache(None)
def cfg(m):
    n,bad=layout(m);F=(1<<n)-1
    out=[sum(1<<j for j in range(n)if (i,j)not in bad)for i in range(n)]
    inc=[sum(1<<i for i in range(n)if (i,j)not in bad)for j in range(n)]
    oo,ii=[F]*(F+1),[F]*(F+1);ix=[which(a)for a in range(F+1)]
    for a in range(1,F+1):
        p=a&-a;i=p.bit_length()-1
        oo[a]=oo[a^p]&out[i];ii[a]=ii[a^p]&inc[i]
    live=tuple((a,b,c)for a,b,c in product(range(n),repeat=3)if (a,b)not in bad and (b,c)not in bad and (c,a)not in bad);I={p:i for i,p in enumerate(live)}
    R=[];P=[0];cols=[]
    for a in range(1,F+1):
        for b in sub(oo[a]):
            for c in sub(oo[b]&ii[a]):
                ids=tuple(I[t]for t in product(ix[a],ix[b],ix[c]))
                cols.extend(ids);P.append(len(cols));R.append((a,b,c))
    A=csc_matrix((np.ones(len(cols),dtype=np.int8),cols,P),shape=(len(live),len(R)))
    return live,R,A,ix,bad

def plan(d,m,l,L,integer=0):
    live,R,A,ix,bad=cfg(m);n=2*d
    T=[1]*(2*m)+[2*l,2*(d-m-l)];assert min(T)>0
    G=[sum(T[k]for k in S)for S in ix]
    D=lambda V:tuple(G[k]for k in V)
    c=np.array([L[tuple(sorted(D(V)))]for V in R],dtype=np.float64);Y=np.ones(len(live))
    J=linprog(c,A_eq=A,b_eq=Y,bounds=(0,None),method='highs');assert J.success,J
    Q=10**6;Z=np.array([floor(Q*u-1e-4)for u in J.eqlin.marginals],dtype=np.int64)
    Ci=c.astype(np.int64)
    v=max(0,int(np.max(A.T@Z-Q*Ci)))
    Z-=v;assert max(A.T@Z-Q*Ci)<=0
    lo=(sum(int(z)for z in Z)+Q-1)//Q
    U=dict(lower=lo,dual_num=Z.tolist(),dual_den=Q,num_boxes=len(R),live_cells=len(live),float_lp=J.fun)
    if integer:
        K=milp(c,integrality=np.ones(len(c)),bounds=Bounds(np.zeros(len(c)),np.ones(len(c))),constraints=LinearConstraint(A,Y,Y),options=dict(time_limit=12.0,mip_rel_gap=0.0))
        if K.x is not None:
            S=[i for i,x in enumerate(K.x)if x>0.5]
            assert np.array_equal(np.ravel(A[:,S].sum(axis=1)),Y)
            U.update(macro_rank=sum(int(Ci[i])for i in S),macro=[(tuple(ix[h]for h in R[i]),D(R[i]),int(Ci[i]))for i in S],integer_completed=K.success)
    r=(n**3+9*n*n+17*n+12)//3
    r-=16*(comb(m+l,3)-comb(l,3))+9*(m*(m-1)+2*m*l)-l*(l-1)-sum(crossprice(m+l-i-1,i)for i in range(m))
    U.update(d=d,m=m,l=l,format=(n,n,n),rank=r,ordinary=L[n,n,n],masks=sum(T[i]*T[j]for i,j in bad))
    U['gain']=min(U['ordinary'],U['lower'])-r
    return U
def run(cap,mm,batch=None):
    L=leaves();t0=time.monotonic();R=[]
    if batch is not None:
        d,m,l=batch;R.append(plan(d,m,l,L,1))
    else:
        for m in range(1,mm+1):
            E=[]
            for d in range(8,cap//2+1):
                for l in range(2,d-m-1):E.append(plan(d,m,l,L))
            R.extend(E);print('m',m,'count',len(E),'boxes',len(cfg(m)[1]),'wins',sum(q['gain']>0 for q in E),'best',max(E,key=lambda q:q['gain'])['gain'],flush=True)
    R.sort(key=lambda q:-q['gain']);S=dict(cap=cap,tested=len(R),wins=sum(q['gain']>0 for q in R),best=R[:25],small=[q for q in R if q['d']<=16][:10],seconds=time.monotonic()-t0,scope='arbitrary unions of literal directed staircase categories; exact integer-rechecked fractional lower relative to frozen leaf price; never a tensor lower bound')
    p=f'B-E35-NESTED-BIFLAG-MACRO-cap{cap}-m{mm}'+(('-d%d-m%d-l%d'%batch)if batch is not None else '')
    Path(p+'.json').write_text(json.dumps(S,indent=2)+'\n');print({k:v if k not in ('best','small')else [{x:y for x,y in a.items()if x!='dual_num'}for a in v[:4]]for k,v in S.items()},flush=True)
if __name__=='__main__':
    A=tuple(map(int,sys.argv[1:]));run(*A[:2],A[2:]or None)
