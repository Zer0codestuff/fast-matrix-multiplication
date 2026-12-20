#!/usr/bin/env python3
"""Deterministic certified matroid-union completion of exact ordinary products."""
from exterior_compile import *
from collections import deque,defaultdict

def sparse(v):
    return {i:x for i,x in enumerate(v)if x}
def axpy(A,B,x):
    if not x:return
    for j,y in B.items():
        z=A.get(j,0)+x*y
        if z:A[j]=z
        elif j in A:del A[j]

def eliminate(B,U):
    v=dict(U);c={}
    for i,(V,L)in sorted(B.items()):
        x=v.get(i,0)
        if x:axpy(v,V,-x);axpy(c,L,x)
    return v,c

def add(B,U,i):
    v,c=eliminate(B,U)
    if not v:return False
    k=min(v);z=v[k];L={i:Q(1)}
    axpy(L,c,-1)
    B[k]={j:x/z for j,x in v.items()},{j:x/z for j,x in L.items()}
    return True

def rank(A):
    B={}
    for i,U in enumerate(A):add(B,U,i)
    return len(B)

def group_protection(Z,K,seed):
    r=len(Z[0]);Q0=[{}, {}, {}];P=[set(),set(),set()];live=[]
    rng=random.Random(seed)
    O=list(range(r))
    if seed%3==0:O.sort(key=lambda i:sum(not any(Z[h][i][1])for h in range(3)))
    elif seed%3==1:O.sort(key=lambda i:(sum(not any(Z[h][i][1])for h in range(3)),rng.random()))
    else:rng.shuffle(O)
    for i in O:
        V=[h for h in range(3)if not any(Z[h][i][1])]
        if not V:live.append(i);continue
        def weight(h):
            new=bool(eliminate(Q0[h],sparse(Z[h][i][0]))[0])
            return (new,len(Q0[h])-len(K[h])/3,rng.random())
        m=min(V,key=weight)
        add(Q0[m],sparse(Z[m][i][0]),i)
        P[m].add(i)
    E=[[eliminate(Q0[h],sparse(z[0]))[0]for z in Z[h]]for h in range(3)]
    return sorted(live),E,P,list(map(len,Q0))

def union(L,E):
    owner={}
    # A validated short augmentation continues until the exact rank dual closes.
    while True:
        B=[{}, {}, {}]
        for x,h in owner.items():assert add(B[h],E[h][x],x)
        U={i:None for i in L if i not in owner}
        walk=deque(U);sink=None
        while walk and sink is None:
            i=walk.popleft()
            for h in range(3):
                if owner.get(i)==h:continue
                t,P=eliminate(B[h],E[h][i])
                if t:sink=(i,h);break
                for j in sorted(P):
                    if j not in U:U[j]=(i,h);walk.append(j)
        if sink is None:
            witness=[rank(E[h][i]for i in U)for h in range(3)]
            value=len(L)-len(U)+sum(witness)
            assert value==len(owner)
            return owner,dict(reachable=len(U),ranks=witness,dual_bound=value)
        i,h=sink;owner[i]=h
        while U[i]is not None:
            i,h=U[i];owner[i]=h

def exact_matroid(T,Z,G,seed):
    L,E,P,span=group_protection(Z,G,seed)
    assert len(set(L))==len(L)
    W,R=union(L,E);I=[sorted(P[h]|{i for i in W if W[i]==h})for h in range(3)]
    n=int(math.isqrt(len(Z[0][0][1])));assert n*n==len(Z[0][0][1])
    M=[dense_rank(Z[h],len(G[h]),n*n,I[h])for h in range(3)]
    assert all(m is not None for m in M)
    A=glue(T,Z,M)
    assert len(A)<=len(L)-len(W)
    return A,dict(literal=len(L),independent=len(W),actual=len(A),protect_rank=span,dual=R,erased=I)

def search(f,n,args):
    d,T,K,H=setup(f,n,args.charts,args.sample,args.orients,args.maxext,args.augment)
    print(json.dumps(dict(source=str(f),target=n,dims=d,parents=len(T),coordinate_min=K[0][0]if K else None,cases=len(H))),flush=True)
    records=[];seen=set()
    for i,(z,K,F)in enumerate(H):
        X=slices(d,n,K,F,T)
        for q in range(args.trials):
            A,R=exact_matroid(T,X,F,q)
            if args.every:e.verify((n,)*3,A)
            k=(len(A),-z,R['independent'],i,q)
            if len(records)<args.replays:records.append((k,A,R))
            elif k<max(records,key=lambda a:a[0])[0]:
                records.remove(max(records,key=lambda a:a[0]));records.append((k,A,R))
    best=K and min(r[0][0]+r[0][1] for r in records)if records else 0
    best=min((r[0][0]for r in records),default=len(T))
    for (x,z,ind,i,q),A,R in sorted(records,key=lambda a:a[0]):
        D0=frozenset((w,tuple(tuple(sorted(U.items()))for U in V))for w,*V in A)
        if D0 in seen:continue
        seen.add(D0);e.verify((n,)*3,A)
        A0,log=e.reduction(A,(n,)*3)if args.reduce else (A,[])
        e.verify((n,)*3,A0)
        print(json.dumps(dict(source=f.name,target=n,id=i,trial=q,reduced=len(A0),deps=log,matroid={a:b for a,b in R.items()if a!='erased'})),flush=True)
        if args.export and len(A0)<=best:
            best=len(A0)
            wpath=D/f'{n}x{n}x{n}_r{best}_Q_exterior-matroid-{f.name.split(".")[0]}-chart-{i}-{q}.fmm.gz'
            writes(wpath,(n,)*3,A0)
            _,K,F=H[i]
            print(json.dumps(dict(witness=wpath.name,core=K,exterior=F,removed=R['erased'],source_sha=hashlib.sha256(f.read_bytes()).hexdigest())),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('spec',nargs='+');a.add_argument('--charts',type=int,default=5);a.add_argument('--orients',type=int,default=8)
    a.add_argument('--sample',type=int,default=1000000);a.add_argument('--maxext',type=int,default=60)
    a.add_argument('--trials',type=int,default=3);a.add_argument('--replays',type=int,default=4);a.add_argument('--augment',action='store_true')
    a.add_argument('--reduce',action='store_true');a.add_argument('--export',action='store_true');a.add_argument('--every',action='store_true')
    o=a.parse_args()
    for spec in o.spec:
        q=spec.split('::');search(Path(q[1]),int(q[0]),o)
