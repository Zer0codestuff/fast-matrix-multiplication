"""Use small modular shadows of the actual paired dictionary to rank exact candidate trades."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-cut',type=int,default=5)
p.add_argument('--states',type=int,default=3);p.add_argument('--limit',type=int,default=48)
p.add_argument('--prime',type=int,default=3);p.add_argument('--tries',type=int,default=12);opt=p.parse_args()
t0=time.monotonic();rng=random.Random(878601)
s=Path('fmm_a949_rational_anchored_bucket_search.py').read_text()
exec(s[s.index("s=Path('fmm_a947"):s.index('out=[]')])
p=opt.prime;inv=np.array([0]+[pow(i,-1,p)for i in range(1,p)],dtype=np.int64)
def mod(x):return x.numerator*pow(x.denominator,-1,p)%p
def RREF(V):
    A=V.copy()%p;rank=0;piv=[]
    for j in range(A.shape[1]):
        U=np.flatnonzero(A[rank:,j])
        if not len(U):continue
        i=int(U[0])+rank;A[[i,rank]]=A[[rank,i]]
        A[rank]=(A[rank]*inv[A[rank,j]])%p
        q=A[:,j].copy();q[rank]=0
        A=(A-q[:,None]*A[rank])%p
        piv.append(j);rank+=1
        if rank==A.shape[0]:break
    return A[:rank],piv
def choose(A,J,need):
    if not J:return []
    _,I=RREF(A[J].T)
    return [J[i]for i in I[:need]]
def pnorm(v):
    j=next((i for i,x in enumerate(v)if x),None)
    return bytes(((v*inv[v[j]])%p).astype(np.uint8)) if j is not None else bytes(len(v))
out=[]
for ix,R in enumerate(F):
    if time.monotonic()-t0>=opt.seconds:break
    T=[]
    for P0 in R['verified'][:opt.limit]:
        Z=[]
        for t in P0:
            A=[tuple(map(Q,r))for r in t[:3]];A[2]=tuple(Q(t[3])*x for x in A[2]);Z.append(tuple(A))
        T.append(Z)
    target=expand(T[0]);Q0=[t for t in T[1:]if len(t)==19];rng.shuffle(Q0);C0=[T[0]]+Q0[:opt.states-1]
    stats=collections.Counter()
    for ax in range(3):
        if time.monotonic()-t0>=opt.seconds:break
        u,v=[k for k in range(3)if k!=ax]
        def pair(t):return norm(t[u])[0],norm(t[v])[0]
        D=list(dict.fromkeys(pair(t)for P0 in T for t in P0));Dpos={k:i for i,k in enumerate(D)}
        dv=len(D[0][1]);X=[{i*dv+j:r*c for i,r in enumerate(z)if r for j,c in enumerate(w)if c}for z,w in D]
        base,Y0=exact(X);dim=len(base);R0=[[q.get(i,Q(0))for i in range(dim)]for q in Y0]
        for P0 in C0:
            if time.monotonic()-t0>=opt.seconds:break
            seed=[Dpos[pair(t)]for t in P0]
            if len(set(seed))!=19:continue
            Q1=[R0[j]for j in seed];B0=[]
            if not all(grow(B0,x)for x in Q1):continue
            for x in R0:
                if grow(B0,x):Q1.append(x)
            C=flint.fmpq_mat([[str(x)for x in q]for q in Q1]).transpose()
            V=C.inv()*flint.fmpq_mat([[str(x)for x in q]for q in R0]).transpose()
            Y=[[Q(str(V[i,j]))for i in range(dim)]for j in range(len(D))]
            K=[[norm(t[u])[1]*norm(t[v])[1]*x for x in t[ax]]for t in P0]
            if any(x.denominator%p==0 for A in Y+K for x in A):continue
            A0=np.array([[mod(x)for x in y]for y in Y],dtype=np.int64)
            Z=np.array([[mod(x)for x in y]for y in K],dtype=np.int64).T
            for n in range(2,opt.max_cut+1):
                for J0 in itertools.combinations(range(19),n):
                    if time.monotonic()-t0>=opt.seconds:break
                    J=list(J0);E,piv=RREF(Z[:,J]);t=len(piv);extra=n-1-t
                    if extra<0 or extra>2:continue
                    stats['cuts']+=1
                    X0=A0[:,J];V=X0.copy()
                    if piv:V=(V-V[:,piv]@E)%p
                    V=np.hstack((V,A0[:,19:]))
                    G=collections.defaultdict(list)
                    vs=(V!=0).any(axis=1)
                    if vs.any():
                        w=np.argmax(V!=0,axis=1)
                        N=(V*inv[V[np.arange(len(D)),w]][:,None])%p
                    else:N=V
                    for i,row in enumerate(N):G[bytes(row.astype(np.uint8))].append(i)
                    z=bytes(V.shape[1]);inside=G.pop(z,[])
                    A=np.hstack((X0,A0[:,19:]))
                    score=choose(A,inside,n-1)
                    hull=[score]if len(score)>=t else []
                    order=sorted(G,key=lambda k:len(G[k]),reverse=True)
                    if extra>=1 and not hull:
                        for k in order:
                            h=choose(A,inside+G[k],n-1)
                            if len(h)>=t+1:hull.append(h)
                    if extra>=2 and len(hull)<opt.tries:
                        # Generate all lines of each sampled plane in the small shadow.
                        for x,y in itertools.combinations(order[:8],2):
                            u0=np.array(list(x),dtype=np.int64);v0=np.array(list(y),dtype=np.int64)
                            J1=inside+G[x]+G[y]
                            for c in range(1,p):
                                w=pnorm((u0+c*v0)%p)
                                if w in G:J1+=G[w]
                            h=choose(A,J1,n-1)
                            if len(h)>=t+2:hull.append(h)
                            if len(hull)>=opt.tries:break
                    for A1 in hull[:opt.tries]:
                        if not A1:continue
                        stats['shadow_hits']+=1
                        ans=rebuild([],seed,D,Y,K,J0,base,A1,u,v,ax)
                        if ans is None:
                            stats['failed_exact_check']+=1;continue
                        assert len(ans)<=18 and expand(ans)==target
                        win=fulltest(ans,R);print('VERIFIED',win,'packet',ix,'axis',ax,'cut',J,flush=True)
                        break
                    if win:break
                if win:break
            if win:break
        if win:break
    out.append(dict(packet=ix,helpers=R['helpers'],stats=dict(stats)))
    print(ix,R['helpers'],dict(stats),flush=True)
    if win:break
with Path(f'FMM-A950-rational-modular-bucket-candidates-p{p}.json').open('x')as file:
    json.dump(dict(results=out,witness=win),file,indent=2);file.write('\n')
