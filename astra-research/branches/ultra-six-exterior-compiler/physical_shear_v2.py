#!/usr/bin/env python3
"""Move the parent physical charts and recompile independent exterior factors exactly."""
from conditional_completion import *
import heapq

def shear(d,R,h,i,j,t):
    q=(h+1)%3;r=(h+2)%3;out=[]
    for w,*V in R:
        U=list(V);A=V[h].copy();C=V[r].copy()
        for k in range(d[q]):
            z=A.get(i*d[q]+k,Q(0))+t*A.get(j*d[q]+k,Q(0))
            if z:A[i*d[q]+k]=z
            elif i*d[q]+k in A:del A[i*d[q]+k]
        for k in range(d[r]):
            z=C.get(k*d[h]+j,Q(0))-t*C.get(k*d[h]+i,Q(0))
            if z:C[k*d[h]+j]=z
            elif k*d[h]+j in C:del C[k*d[h]+j]
        U[h]=A;U[r]=C
        out.append((w,*U))
    return out

def p_rank(R,n,m,p=65521):
    i=(m+1)%3;j=(m+2)%3;P={}
    for w,*V in R:
        A={u*n*n+v:x*y%p for (u,x),(v,y)in product(((k,factor(z,p))for k,z in V[i].items()),((k,factor(z,p))for k,z in V[j].items()))if x*y%p}
        while A:
            q=min(A);x=A[q]
            if q not in P:
                z=pow(x,-1,p);P[q]={j:v*z%p for j,v in A.items()}
                break
            for k,v in P[q].items():
                z=(A.get(k,0)-x*v)%p
                if z:A[k]=z
                elif k in A:del A[k]
    return len(P)

def find_frontier(f,n,args):
    d,T=import_seed(f);e.verify(d,T)
    d,T,C,H=setup(f,n,args.charts,args.sample,args.orients,args.maxext,True)
    R=[]
    for i,(l,K,F)in enumerate(H):
        S=slices(d,n,K,F,T)
        A,r=exact_matroid(T,S,F,0)
        R.append((len(A),i,r['independent']))
    old=sorted(R)[:args.keep]
    rng=random.Random(args.seed);pool=[];hist=Counter();seen=set();qual=[];best=len(T)
    for it in range(args.steps):
        if it%11==0 or not pool:
            q,i,u=old[rng.randrange(len(old))];B0=T;word=[]
        else:
            q,i,u,B0,word=pool[rng.randrange(len(pool))]
        z,K,G=H[i]
        h=rng.choice([h for h in range(3)if d[h]>n])
        core=rng.choice(K[h]);reserve=rng.choice(tuple(j for j in range(d[h])if j not in K[h]))
        a,b=(core,reserve)if rng.randrange(2)else(reserve,core)
        t=rng.choice((Q(-1),Q(1),Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2)))
        W=word+[(h,a,b,str(t))]
        key=(i,tuple(W))
        if key in seen:continue
        seen.add(key)
        U=shear(d,B0,h,a,b,t);S=slices(d,n,K,G,U)
        X,Q0=exact_matroid(U,S,G,rng.randrange(9))
        r=len(X)
        guess=min(p_rank(X,n,h0)for h0 in range(3))if r<=old[0][0]+2 else r
        hist[r,guess]+=1
        C0=(guess,i,r,U,W)
        if len(pool)<args.keep:pool.append(C0)
        else:
            w=max(range(len(pool)),key=lambda j:(pool[j][0],pool[j][2],len(pool[j][4])))
            if (guess,r,len(W))<=(pool[w][0],pool[w][2],len(pool[w][4])) or rng.randrange(19)==0:
                pool[w]=C0
        if guess<=old[0][0] and (len(qual)<args.qual or guess<max(q[0]for q in qual)):
            Q1=(guess,it,i,r,U,W,Q0)
            if len(qual)>=args.qual:qual.remove(max(qual,key=lambda q:q[0]))
            qual.append(Q1)
        if it%args.progress==0:print(json.dumps(dict(source=f.name,target=n,step=it,raw=r,rank_guess=guess,flags=len(seen))),flush=True)
    for guess,it,i,r,U,W,Q0 in sorted(qual,key=lambda z:(z[0],z[3],z[1])):
        z,K,G=H[i];Z=slices(d,n,K,G,U)
        M=[dense_rank(Z[h],len(G[h]),n*n,Q0['erased'][h])for h in range(3)]
        assert all(m is not None for m in M)
        L=implant(d,n,K,G,M);R=pull(U,L);T0=rank_ordinary(R,n)
        W0,log=e.reduction(T0,(n,)*3);e.verify((n,)*3,W0)
        A=[W0]
        if len(W0)<=args.open:
            for h in range(3):
                L,Z=conditional_attempt(d,n,U,L,h,R,35,497+it+h*127)
                R=pull(U,L)
                P,s=sparse_pair_relift(R,n,h,4000,1);A.append(P)
        V=min(A,key=len);V,log=e.reduction(V,(n,)*3);e.verify((n,)*3,V)
        if len(V)<best:
            best=len(V);f0=D/f'{n}x{n}x{n}_r{best}_Q_shear-exterior-{f.name.split(".")[0]}.fmm.gz'
            writes(f0,(n,)*3,V)
            print(json.dumps(dict(source=f.name,target=n,witness=f0.name,actual=best,brent=n**6,chart=i,K=K,F=G,word=W,flags=Q0)),flush=True)
        if (n==5 and best<93)or(n==7 and best<246)or(n==9 and best<486)or(n==10 and best<651):return
    print(json.dumps(dict(source=f.name,target=n,profile={str(x):v for x,v in hist.items()},exact_best=best,trials=len(seen),replayed=len(qual))),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('spec',nargs='+')
    a.add_argument('--charts',type=int,default=5);a.add_argument('--orients',type=int,default=8);a.add_argument('--sample',type=int,default=1000000);a.add_argument('--maxext',type=int,default=60)
    a.add_argument('--keep',type=int,default=12);a.add_argument('--steps',type=int,default=350);a.add_argument('--qual',type=int,default=16)
    a.add_argument('--seed',type=int,default=6917);a.add_argument('--progress',type=int,default=80);a.add_argument('--open',type=int,default=96)
    o=a.parse_args()
    for spec in o.spec:
        q=spec.split('::');find_frontier(Path(q[1]),int(q[0]),o)
