#!/usr/bin/env python3
"""Open the exact full conditional annihilator after two exterior legs have moved."""
from exterior_matroids import *
from paired_square import qprim
from ghost_dyads import null_space,split_optimize,canonical,branch_with_seed
from crop_fill import merge

def implant(d,n,K,G,M):
    L=[]
    for h in range(3):
        q=(h+1)%3;A=[{}for _ in range(d[h]*d[q])]
        for i,j in product(range(n),repeat=2):A[K[h][i]*d[q]+K[q][j]]={n*i+j:Q(1)}
        for j,k in enumerate(G[h]):A[k]={i:r[j]for i,r in enumerate(M[h])if r[j]}
        L.append(tuple(A))
    return tuple(L)

def pull(T,L):
    G=[]
    for w,*V in T:
        R=[]
        for h,A in enumerate(V):
            S={}
            for j,x in A.items():axpy(S,L[h][j],x)
            R.append(S)
        G.append((w,*R))
    return G

def rank_ordinary(R,n):
    V=[(w,*G)for w,*G in R if all(G)]
    e.verify((n,)*3,V);return V

def lose_condition(d,n,L,h):
    q=(h+1)%3;r=(h+2)%3;F=[]
    for a,b in product(range(d[h]),range(d[q])):
        M={}
        for c in range(d[r]):
            for (i,u),(j,v) in product(L[q][b*d[r]+c].items(),L[r][c*d[h]+a].items()):
                k=i*n*n+j;M[k]=M.get(k,0)+u*v
        F.append({j:x for j,x in M.items()if x})
    K={};H=[]
    for j,M in enumerate(F):
        v,z=eliminate(K,M)
        if v:
            assert add(K,M,j)
        else:
            c={j:Q(1)};axpy(c,z,-1);H.append(c)
            A={}
            for i,x in c.items():axpy(A,F[i],x)
            assert not A
    return H

def sparse_pair_relift(R,n,h,cap,branches=0):
    D0=defaultdict(dict);l=(h+1)%3;r=(h+2)%3
    for w,*V in R:
        A,a=qprim(V[l]);C,b=qprim(V[r])
        if not A or not C:continue
        L=D0[A,C];axpy(L,V[h],w*a*b)
    Z=[(s,tuple(sorted(f.items())))for s,f in sorted(D0.items())]
    K=null_space([p for p,f in Z],n)
    L=[[]for _ in Z]
    for j,B0 in enumerate(K):
        for i,x in B0:L[i].append((j,x))
    L=[tuple(E)for E in L];G=defaultdict(int);must=0;free=0
    for E,(s,f) in zip(L,Z):
        if not E:
            must+=bool(f)
            continue
        a,b=canonical(E,tuple((i,-v)for i,v in f));G[a,b]+=1;free+=1
    F0=[(a,b,w)for (a,b),w in sorted(G.items(),key=lambda x:-x[1])]
    V=[split_optimize(F0,cap)]
    for a,b,w in F0:
        if b and len(V)<=branches:V.append(branch_with_seed(F0,(a,b),max(1000,cap//4)))
    score,T,steps,complete=max(V,key=lambda C:C[0])
    B={i:dict(q)for i,p,q in T};U=[]
    for ((A,C),f),E in zip(Z,L):
        y=dict(f)
        for i,c in E:axpy(y,B.get(i,{}),c)
        if y:
            P=[None]*3;P[l]=dict(A);P[r]=dict(C);P[h]=y
            U.append((Q(1),*P))
    assert len(U)==must+free-score
    e.verify((n,)*3,U)
    return U,dict(positive_pairs=len(Z),kernel=len(K),fixed=must,fit=len(U),complete=complete,steps=steps)

def conditional_attempt(d,n,T,L,h,R,trials,seed):
    N=lose_condition(d,n,L,h)
    if not N:return L,dict(nullity=0,live=sum(all(V)for w,*V in R))
    J=[i for i,(w,*V)in enumerate(R)if all(V[j]for j in range(3)if j!=h)]
    E={i:tuple(sum(x*T[i][h+1].get(j,0)for j,x in q.items())for q in N)for i in J}
    Y={i:tuple(-R[i][h+1].get(j,Q(0))for j in range(n*n))for i in J}
    best=sum(all(V)for w,*V in R);M=None;rng=random.Random(seed)
    P0=[i for i in J if any(E[i])]
    K0=Counter((E[i],Y[i])for i in P0)
    for it in range(trials):
        r={}
        def priority(i):return (K0[E[i],Y[i]]*(2 if it%3!=1 else 1)+(1 if not any(Y[i])else 0)+rng.random()*(3 if it%2 else 1))
        for i in sorted(P0,key=priority,reverse=True):
            z=sparse((*E[i],*Y[i]));v,c=eliminate(r,z)
            if v and min(v)<len(N):assert add(r,z,i)
        R0={}
        # The echelon basis contains only compatible selected constraints.
        for j,(A,C)in sorted(r.items(),reverse=True):
            y={k-len(N):x for k,x in A.items()if k>=len(N)}
            for i,x in A.items():
                if i!=j and i in R0:axpy(y,R0[i],-x)
            R0[j]=y
        loss=0
        for i in J:
            v={}
            for j,x in enumerate(E[i]):axpy(v,R0.get(j,{}),x)
            loss+=sparse(Y[i])==v
        new=len(J)-loss
        if new<best:best=new;M=R0
    if M is None:return L,dict(nullity=len(N),live=best)
    G=[dict(A)for A in L[h]]
    for j,r in M.items():
        for i,x in N[j].items():axpy(G[i],r,x)
    U=list(L);U[h]=tuple(G);U=tuple(U)
    V=rank_ordinary(pull(T,U),n)
    assert len(V)==best
    return U,dict(nullity=len(N),live=best)

def parse_record(f,recipe):
    A=[json.loads(l)for l in Path(recipe).read_text().splitlines()]
    H=[]
    for d in A:
        V=d.get('verified',d)
        if 'core' not in V or 'exterior' not in V or 'removed' not in V:continue
        target=d.get('target',len(V['core'][0]))
        if not ((d.get('source')or V.get('witness')or '').split('/')[-1].find(f.name.split('.')[0])>=0):continue
        H.append((target,V['core'],V['exterior'],V['removed']))
    return H

def load_emb(f,K,T,d,n,G,L):
    S=slices(d,n,K,G,T)
    M=[dense_rank(S[h],len(G[h]),n*n,L[h])for h in range(3)]
    assert all(m is not None for m in M)
    A=implant(d,n,K,G,M)
    return A

def start_states(f,T,d,n,args):
    if args.recipe:
        for i,(target,K,G,L)in enumerate(parse_record(f,args.recipe)):
            if target!=n:continue
            yield f'pinned:{i}',load_emb(f,K,T,d,n,G,L)
    d,T,K,H=setup(f,n,args.charts,args.sample,args.orients,args.maxext,True)
    P=[]
    for i,(z,K,F)in enumerate(H):
        S=slices(d,n,K,F,T)
        for q in range(args.matroid_trials):
            A,R=exact_matroid(T,S,F,q)
            P.append((len(A),i,q,R['erased']))
    for rr,i,q,J in sorted(P)[:args.starts]:
        z,K,F=H[i]
        yield f'matroid:{i}:{q}',load_emb(f,K,T,d,n,F,J)

def search(f,n,args):
    d,T=import_seed(f);e.verify(d,T)
    best=len(T)
    for j,(name,L)in enumerate(start_states(f,T,d,n,args)):
        R=pull(T,L);V=rank_ordinary(R,n)
        prior=len(V)
        for i in range(args.rounds):
            changed=False
            for h in range(3):
                L0,A=conditional_attempt(d,n,T,L,h,R,args.trials,12371+i*7+h*273+j)
                if L0!=L:
                    R=pull(T,L0);L=L0;changed=True
                print(json.dumps(dict(source=f.name,target=n,start=name,round=i,mode=h,conditional=A)),flush=True)
            if not changed:break
        cand=[rank_ordinary(R,n)]
        for h in range(3):
            U,s=sparse_pair_relift(R,n,h,args.cap,args.branches)
            cand.append(U)
            print(json.dumps(dict(source=f.name,target=n,start=name,mode=h,ghost=s)),flush=True)
        for U in sorted(cand,key=len)[:1]:
            V,H=e.reduction(U,(n,)*3);e.verify((n,)*3,V)
            if len(V)<best:
                best=len(V);f0=D/f'{n}x{n}x{n}_r{best}_Q_conditional-{f.name.split(".")[0]}.fmm.gz'
                writes(f0,(n,)*3,V)
                print(json.dumps(dict(source=f.name,target=n,start=name,original=prior,after=best,dependencies=H,brent=n**6,witness=f0.name)),flush=True)
        if (n==5 and best<93)or(n==7 and best<246)or(n==9 and best<486)or(n==10 and best<651):return

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('spec',nargs='+');a.add_argument('--recipe')
    a.add_argument('--charts',type=int,default=5);a.add_argument('--orients',type=int,default=8);a.add_argument('--sample',type=int,default=1000000);a.add_argument('--maxext',type=int,default=60)
    a.add_argument('--starts',type=int,default=12);a.add_argument('--matroid-trials',type=int,default=2)
    a.add_argument('--rounds',type=int,default=4);a.add_argument('--trials',type=int,default=60);a.add_argument('--cap',type=int,default=12000);a.add_argument('--branches',type=int,default=2)
    o=a.parse_args()
    for spec in o.spec:
        q=spec.split('::');search(Path(q[1]),int(q[0]),o)
