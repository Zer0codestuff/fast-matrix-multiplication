"""One A→B block absent in each cyclic leg: exact fractional leaf-price dual."""
from itertools import product
from math import comb,floor
from pathlib import Path
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
import json,time,sys
from regroup_E35_band_matched import leaves

def cfg():
    live=tuple((a,b,c)for a,b,c in product(range(3),repeat=3)if (0,1)not in ((a,b),(b,c),(c,a)))
    I={p:i for i,p in enumerate(live)};R=[];U=[]
    for q in product(range(1,8),repeat=3):
        F=tuple(tuple(j for j in range(3)if s>>j&1)for s in q)
        X=tuple(product(*F))
        if not all(i in I for i in X):continue
        L=np.zeros(len(live));L[[I[i]for i in X]]=1;R.append(F);U.append(L)
    return live,R,np.array(U).T
A,R,B=cfg()
def cn(d,m,L,integer):
    n=2*d
    h=(m,m,n-2*m);s=[tuple(sum(h[a]for a in J)for J in Q)for Q in R];p=np.array([L[tuple(sorted(q))]for q in s],dtype=np.int64)
    U=linprog(p,A_eq=B,b_eq=np.ones(len(A)),bounds=(0,None),method='highs');assert U.success
    D=10**6;Z=np.array([floor(D*x-1e-4)for x in U.eqlin.marginals],dtype=np.int64);Y=B.astype(np.int64)
    v=max(0,int(np.max(Y.T@Z-D*p)));Z-=v;assert max(Y.T@Z-D*p)<=0
    lo=(sum(int(z)for z in Z)+D-1)//D
    base=(n**3+9*n*n+17*n+12)//3
    r=base-16*comb(m,3)+3*m*(m-1)+2*L[m,m,m]
    J=dict(d=d,m=m,r=r,base=base,price_inner=L[m,m,m],ordinary=L[n,n,n],lower=lo,gain=min(lo,L[n,n,n])-r,dual=Z.tolist(),dual_scale=D)
    if integer:
        K=milp(p,integrality=np.ones(len(p)),bounds=Bounds(np.zeros(len(p)),np.ones(len(p))),constraints=LinearConstraint(B,np.ones(len(A)),np.ones(len(A))),options=dict(time_limit=8.0,mip_rel_gap=0.0))
        if K.x is not None:
            T=[i for i,t in enumerate(K.x)if t>0.5]
            assert min(Y[:,T].sum(axis=1))==max(Y[:,T].sum(axis=1))==1
            J.update(macro_rank=sum(int(p[i])for i in T),macro=[(R[i],s[i],int(p[i]))for i in T],integer_completed=K.success)
    return J
def run(cap):
    L=leaves();t0=time.monotonic();R0=[cn(d,m,L,False)for d in range(8,cap//2+1)for m in range(3,d)]
    R0.sort(key=lambda q:-q['gain']);top=R0[:25];small=[q for q in R0 if q['d']<=17][:10]
    P=[cn(d,m,L,True)for d,m in ((15,12),(17,14))]
    J=dict(cap=cap,tested=len(R0),wins=sum(u['gain']>0 for u in R0),top=top,small=small,fixtures=P,seconds=time.monotonic()-t0,scope='same one-block masks in cyclic factors, fractional dual checked exactly over all 3 category boxes; hierarchy core leaf price from pinned local rank table; no general tensor lower nor unmasked gain')
    Path(f'B-E35-ONEBLOCK-TRIANGULAR-MACRO-cap{cap}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('top','small','fixtures')else [{x:y for x,y in a.items()if x not in ('dual','macro')}for a in v[:4]]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 64)
