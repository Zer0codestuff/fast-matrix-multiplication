#!/usr/bin/env python3
"""Walk exact fiber moves of the near-25 seed while preserving all but current ghosts."""
from F861_WIDTH8_BILATERAL_NILPOTENT_GHOST_SCOUT import *
from collections import deque
import argparse

def seed(i,j,h,L):
    A0,B0,C0=X19[i]
    e=val(B0);a=tuple(B0.get((k,e),0)for k in st)
    q=tuple(SD[j][1].get((k,0),0)for k in st)
    chart=match(a,q,p,Rng,0)
    if chart is None:return
    Y=X19+[tuple(f for f in t)for t in isog(*chart,p)]
    A1,B1,C1=Y[19+j]
    e2=val(C0);B=shift(B0,-e);A=shift(A0,e+e2);C=shift(C0,-e2)
    R=target(B,A,shift(C1,-h),p);S=target(B,shift(A1,h),C,p)
    X=solver(gen(Y,i,19+j,0,L,p),p)(R)
    Z=solver(gen(Y,i,19+j,1,L,p),p)(S)
    if X is None or Z is None:return
    return getmerge(update(update(Y,X,p),Z,p),i,j,A,B,C,A1,C1,h,p)

def state(T):
    return tuple(tuple(tuple(sorted(M.items())) for M in X)for X in T)
def error(T):
    E=brent(T,p)
    for k,x in wanted.items():put(E,k,-x,p)
    return E

def gen_fiber(T,axis,L):
    other=[i for i in range(3) if i!=axis]
    cand=[]
    for i,t in enumerate(T):
        A,C=[t[k] for k in other]
        if not A or not C:continue
        X=mul(A,C,p)
        d=min(e for a,c,e in X)
        for t in range(L-d,1-d):
            cand.append(((i,axis,0,t),{(a,c,e+t):v for (a,c,e),v in X.items() if e+t<=0}))
    return cand

def masked(cand,drop):
    return [(v,{k:x for k,x in D.items() if k not in drop})for v,D in cand]

def try_repairs(T,E,L):
    for axis in range(3):
        other=[i for i in range(3) if i!=axis]
        cand=gen_fiber(T,axis,L)
        g=solver(cand,p)
        res=[]
        for z in set(k[axis] for k in E):
            er={(k[other[0]],k[other[1]],k[3]):-v%p for k,v in E.items() if k[axis]==z}
            ans=g(er)
            if ans is None:break
            res.extend(((i,j,z,e),x) for (i,j,k,e),x in ans)
        else:
            Y=update(T,res,p)
            assert not error(Y)
            return Y,('repair',axis,res)

def allowed_row(E,kind):
    G=set(E)
    for A,B,C,e in E:
        if e!=0:continue
        if kind in (1,3):
            G.update((A,B,10*w+C%10,0)for w in range(1,9))
        if kind in (2,3):
            G.update((10*w+A%10,B,C,0)for w in range(1,9))
    return G

def try_row_repair(T,E,G,L,p):
    allow={k for k in G if k[3]==0 and k[0]//10!=k[2]//10}
    blocked={k:v for k,v in E.items() if k not in allow}
    if not blocked:
        Z=nil_flag(T,wanted,p)
        if Z is not None:return Z,('row ready',len(E))
    for axis in (0,1,2):
        other=[i for i in range(3) if i!=axis]
        cand=gen_fiber(T,axis,L)
        res=[]
        for z in set(k[axis] for k in blocked):
            drop={(k[other[0]],k[other[1]],k[3])for k in allow if k[axis]==z}
            g=solver(masked(cand,drop),p)
            er={(k[other[0]],k[other[1]],k[3]):-v%p for k,v in blocked.items() if k[axis]==z}
            ans=g(er)
            if ans is None:break
            res.extend(((i,j,z,e),x) for (i,j,k,e),x in ans)
        else:
            Y=update(T,res,p)
            assert all(k in allow for k in error(Y))
            Z=nil_flag(Y,wanted,p)
            if Z is not None:return Z,('row repair',axis,res)

def moves(T,E,L,rng,nn,G):
    for axis in range(3):
        c=gen_fiber(T,axis,L)
        other=[i for i in range(3) if i!=axis]
        # Include every ghost's mode-axis slab, and one random other slab.
        coords=sorted(set(k[axis]for k in E))
        fullcoords=st if axis==1 else OIDS+LIDS
        coords+=rng.sample(list(fullcoords),1)
        for z in coords:
            drop={(k[other[0]],k[other[1]],k[3])for k in G if k[axis]==z}
            cand=masked(c,drop)
            f=solver(cand,p)
            cand=cand[:];rng.shuffle(cand)
            nz=0
            for key,im in cand:
                ans=f(im);assert ans is not None
                nx={(i,j,z,e):(-x)%p for (i,j,k,e),x in ans}
                put(nx,(key[0],key[1],z,key[3]),1,p)
                if not nx or all(T[i][j].get((k,e),0)+x==0 for (i,j,k,e),x in nx.items()):continue
                if any(not f for t in T for f in t):continue
                nz+=1
                for sc in (1,p-1,rng.randint(1,p-1)):
                    U=[(k,v*sc%p) for k,v in nx.items()]
                    Z=update(T,U,p)
                    E2=error(Z)
                    assert set(E2)<=G
                    if state(Z)==state(T):continue
                    yield Z,E2,U
                if nz>=nn:break

def run(L,nn,limit,row):
    rng=Random(862); seen=set(); queue=deque(); cycles=0
    for i,j,h in ((2,2,-3),(4,2,-3),(0,1,-2),(0,2,-2),(1,3,-2),(2,3,-3)):
        T=seed(i,j,h,L)
        if T:
            queue.append((T,error(T),[(i,j,h)],allowed_row(error(T),row)))
    bestr=999
    while queue and cycles<limit:
        T,E,h,G=queue.popleft()
        k=state(T)
        if k in seen:continue
        seen.add(k);cycles+=1
        if len(E)<bestr:
            bestr=len(E);print('best',bestr,'cycles',cycles,'seed',h[0], 'len',len(h),flush=True)
        if not E:return T,h
        Z=try_repairs(T,E,L)
        if Z:return Z[0],h+[Z[1]]
        if row:
            Z=try_row_repair(T,E,G,L,p)
            if Z:return Z[0],h+[Z[1]]
        if all(e==0 for a,b,c,e in E):
            Z=nil_flag(T,wanted,p)
            if Z is not None:return Z,h+['nil flag']
        if cycles%50==0:print('at',cycles,'queue',len(queue),'seen',len(seen),'E',len(E),flush=True)
        for Z,E2,U in moves(T,E,L,rng,nn,G):
            if any(not f for term in Z for f in term):continue
            if len(E2)<len(E):queue.appendleft((Z,E2,h+[U],G))
            else:queue.append((Z,E2,h+[U],G))
    print('FINAL',cycles,'seen',len(seen),'best',bestr)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--lower',type=int,default=-3);a.add_argument('--choices',type=int,default=3);a.add_argument('--limit',type=int,default=1100)
    a.add_argument('--row',type=int,default=0)
    w=a.parse_args();out=run(w.lower,w.choices,w.limit,w.row)
    if out:
        Z,h=out
        assert brent(Z,p)==wanted
        with open('F862-width8_r25_p101.json','w') as f:json.dump({'moves':h,'tape':[[[[i,e,x]for (i,e),x in f.items()]for f in t]for t in Z]},f)
        print('WIN',h)
