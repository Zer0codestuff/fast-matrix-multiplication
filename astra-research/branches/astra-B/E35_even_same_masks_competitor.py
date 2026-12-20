"""Complete row-plane inventory for a 2×w even LITA hole, exact Q.

Search high-weight compatible column subspaces in a fixed source afterwards.
"""
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
from flint import fmpq_mat, fmpq
from math import gcd,lcm
from random import Random
import gzip,sys,json,time
from install_E51_column_aggregate import load,read


def primitive(v):
    z=lcm(*(x.q for x in v));k=[int(x*z)for x in v];g=gcd(*k);assert g
    if next(x for x in k if x)<0:g=-g
    return tuple(x//g for x in k)


def rref(B):
    T,r=fmpq_mat(B).rref();return tuple(primitive([T[i,j]for j in range(T.ncols())])for i in range(r))


def incidence(plane):
    u,v=plane;i=next(i for i,x in enumerate(u)if x);j=next(j for j,y in enumerate(v)if u[i]*y-v[i]*u[j]);D=u[i]*v[j]-v[i]*u[j]
    def contains(w):
        x,y=v[j]*w[i]-v[i]*w[j],u[i]*w[j]-u[j]*w[i]
        if not (x or y):return False
        return all(D*z==x*a+y*b for z,a,b in zip(w,u,v,strict=True))
    return contains


def plane_inventory(A):
    rows=defaultdict(list);p2=defaultdict(list)
    for i,(V,_) in A.items():
        if len(V)==1:rows[V[0]].append(i)
        else:assert len(V)==2;p2[V].append(i)
    seen={};top=[]
    for U in [*p2,*combinations(rows,2)]:
        chk=incidence(U);I=tuple(u for u in rows if chk(u))
        # >=2 row rays determine this exact plane; rank-two packets
        # with just one or no known ray are independent candidates.
        if len(I)>1 and I in seen:continue
        V=rref(U)
        if len(I)>1:seen[I]=V
        E=[i for k in I for i in rows[k]]+p2.get(V,[])
        if E:top.append((len(E),V,tuple(sorted(E))))
    # Any plane with fewer than two rays and no rank-two packet
    # can kill at most the single-ray count below.
    return sorted(set(top),reverse=True),max(map(len,rows.values())),(len(rows),len(p2))


def build(A,t,w,rng):
    H=defaultdict(list)
    for j in t:H[A[j][1]].append(j)
    def add(Q,B):return rref([*Q,*B])
    def optimize(Z):
        Q=()
        for U in Z:
            G=add(Q,U)
            if len(G)<=w:Q=G
            if len(Q)==w:break
        piv=[next(j for j,w in enumerate(U)if w)for U in Q]
        def contains(B):
            for T in B:
                denom=lcm(*(U[h]for U,h in zip(Q,piv,strict=True)));v=[(denom//U[h])*T[h]for h,U in zip(piv,Q,strict=True)]
                if any(denom*a!=sum(s*U[j]for s,U in zip(v,Q,strict=True))for j,a in enumerate(T)):return False
            return True
        yes=tuple(i for U,L in H.items()if contains(U)for i in L)
        return len(yes),Q,yes
    order=sorted(H,key=lambda V:(-len(H[V]),len(V),V));res=optimize(order)
    for z in range(rng[1]):
        G=sorted(order,key=lambda V:-len(H[V])*(.45+1.1*rng[0].random())+.12*len(V));P=optimize(G)
        if P[0]>res[0]:res=P
    return res


def run(path,w,mode,limit):
    t0=time.monotonic()
    with gzip.open(path,'rt')as f:S,n=load(f);U=list(map(read,f));assert len(U)==n
    n0,n1=S[mode],S[(mode+1)%3];A={};cnt=Counter()
    for i,(q,V) in enumerate(U):
        X=dict(V[mode]);B=fmpq_mat([[X.get(v*n1+u,0)for v in range(n0)]for u in range(n1)]);R,r=B.rref();cnt[r]+=1
        if r<=2:
            P=tuple(primitive([R[j,k]for k in range(n0)])for j in range(r));Q,rr=B.transpose().rref();assert rr==r
            A[i]=(P,tuple(primitive([Q[j,k]for k in range(n1)])for j in range(r)))
    E,r0,counts=plane_inventory(A);best=(0,(),(),());log=[];rng=Random(620391+mode)
    print('inventory',len(E),'max row',E[0][0],'single ray max',r0,counts,'seconds',time.monotonic()-t0,flush=True)
    for m,(v,P,T) in enumerate(E[:limit]):
        if v<best[0]:break
        n,Q,Z=build(A,T,w,(rng,20 if m<30 else 3));log.append((v,n))
        if n>best[0]:best=n,P,Q,Z;print('best',m,v,n,'seconds',time.monotonic()-t0,flush=True)
    J=dict(shape=S,archive=str(path),mode=mode,width=w,rank_distribution=dict(cnt),row_ray_count=counts[0],unordered_r2_count=counts[1],row_plane_max=E[0][0],pure_row_ray_max=r0,n_row_planes=len(E),ran=len(log),winner=dict(dropped=best[0],row_rays=best[1],column_rays=best[2],indices=best[3]),log=log,seconds=time.monotonic()-t0,scope='complete exact Q inventory for row-dimension 2, greedy explicit subspaces at column width specified, not a proof of column optimum')
    Path(f'B-EVEN-SAME-MASKS-{n0}x{n1}-MODE{mode}-W{w}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('winner','log')},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),*map(int,sys.argv[2:5]))
