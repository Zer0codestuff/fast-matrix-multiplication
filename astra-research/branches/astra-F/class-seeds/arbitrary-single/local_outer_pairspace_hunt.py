#!/usr/bin/env python3
"""Positive hunt: realize a local pairspan from a feasible one-out mod4 kernel."""
from local_outer_joint_mod4 import *
from math import comb

def first_kernel(F0,D0,d,q,K0,rng,cap=3000):
    pack=lambda t:sum(v<<(i*K0) for i,v in enumerate(t))
    Ds=list(system_cols(pack(t) for t in D0).values());L=len(Ds)+1
    mask=(1<<L)-1;rhs=1<<(L-1)
    D=[tuple((v>>(K0*i))&((1<<K0)-1) for i in range(d)) for v in Ds]
    perm=list(range(d));rng.shuffle(perm)
    P=[]
    for i in perm:
        P.append(sum((sum(((t[i]>>j)&1)<<a for a,t in enumerate(D)) | (((F0[i]>>j)&1)<<(L-1)))<<(j*L) for j in range(K0)))
    V=[0]*(1<<d)
    for i in range(1,len(V)):
        y=i&-i;V[i]=V[i^y]^P[y.bit_length()-1]
    ctl=[0]
    def push(E,v):
        zz=V[v];F=E.copy()
        for i in range(K0):
            x=zz&mask;zz>>=L
            while x and x!=rhs:
                h=(x^rhs if x&rhs else x).bit_length()-1
                y=F.get(h)
                if y is None:F[h]=x;break
                x^=y
            if x==rhs:return None
        return F
    def visit(E,k,P0,low):
        if k==d-q:return E
        if ctl[0]>=cap:return None
        for r in range(low,q+k+1):
            trials=[v for v in range(1<<r,1<<(r+1)) if not v&P0]
            rng.shuffle(trials)
            for v in trials:
                ctl[0]+=1
                if ctl[0]>cap:return None
                A=push(E,v)
                if A is None:continue
                ans=visit(A,k+1,P0|(1<<r),r+1)
                if ans is not None:return ans
        return None
    E=visit({},0,0,0)
    if E is None:return
    free=((1<<(L-1))-1)^sum(1<<k for k in E)
    for _ in range(5):
        x=rng.getrandbits(L-1)&free
        for h in sorted(E):
            a=E[h]
            if ((a&x).bit_count()%2)^bool(a&rhs):x|=1<<h
        yield [a^xor_words(D[i][j] for i in bits(x)) for j,a in enumerate(F0)]

def invert(Z):
    P={};E=[0]*16
    for i,x in enumerate(Z):
        v=1<<i
        while x:
            h=x.bit_length()-1
            if h not in P:P[h]=(x,v);break
            y,z=P[h];x^=y;v^=z
        assert x
    for i in range(16):
        x=1<<i;v=0
        while x:
            h=x.bit_length()-1;y,z=P[h];x^=y;v^=z
        E[i]=v
    return E

def run(S,R,J,args,rng,ct,out):
    U=affine(S,R,J)
    if U is None:return
    IX=set(bits(J));rr,T,D,F,E1=U;m=args.mode
    a,b=(m+1)%3,(m+2)%3;d=16-rr[m];K0=rr[a]*rr[b];q=args.budget-rr[m]
    UU=[invert(basis2([S[i][m] for i in IX])[1]) for m in range(3)]
    def mat(a0,b0):return sum(b0<<(rr[b]*j) for j in bits(a0))
    slices=[xor_words(mat(T[i][a],T[i][b]) for i in IX if T[i][m]>>k&1) for k in range(rr[m])]
    W=system_cols(slices);assert len(W)==rr[m]
    piv=sorted(W,reverse=True)
    def red(x):
        for j in piv:
            if x>>j&1:x^=W[j]
        return x
    M=[]
    for k in range(rr[m],16):
        p=[]
        for j,l in product(range(rr[a]),range(rr[b])):
            Q=[0]*3;Q[a]=j;Q[b]=l;Q[m]=k
            p.append((Q[0]*16+Q[1])*16+Q[2])
        M.append(tuple(p))
    def unpack(x):
        return tuple(red(sum(((x>>h)&1)<<i for i,h in enumerate(L))) for L in M)
    F0=unpack(F);D0=sorted(set(unpack(x) for x in D)-{(0,)*d})
    G=defaultdict(list)
    for x,y in product(range(1,1<<rr[a]),range(1,1<<rr[b])):
        z=mat(x,y);G[red(z)].append((x,y,z))
    seen=set();visited_smaller=set()
    def exact(Z,L=None):
        key=tuple(sorted(Z))
        if key in seen:return
        seen.add(key);ct['pairspans']+=1
        L=sum((G.get(z,[]) for z in key),[])
        ct['max_rank_ones']=max(ct['max_rank_ones'],len(L))
        if len(L)<args.budget:return
        if comb(len(L),args.budget)>20000:ct['over_combo_cap']+=1;return
        for Y in combinations(L,args.budget):
            B={}
            for j,(_,_,v) in enumerate(Y):
                x=1<<j
                while v:
                    h=v.bit_length()-1
                    if h not in B:B[h]=(v,x);break
                    t,z=B[h];v^=t;x^=z
            if len(B)!=args.budget:continue
            Cc=[0]*args.budget
            for j,v in enumerate(slices):
                u=0
                while v:
                    h=v.bit_length()-1
                    if h not in B:raise AssertionError('missing slices')
                    t,x=B[h];v^=t;u^=x
                for i in bits(u):Cc[i]^=1<<j
            if not all(Cc):continue
            new=[]
            for (v,w,_),z in zip(Y,Cc):
                D1=[0]*3;D1[a]=v;D1[b]=w;D1[m]=z
                new.append(tuple(apply(Z,x) for Z,x in zip(UU,D1)))
            if set(new)&{tuple(S[i]) for i in IX}:continue
            P=[tuple(x) for i,x in enumerate(S) if i not in IX]+new
            rr0=residual(P,shape,goal);ct['exact_new_binary']+=1
            if member(system_cols(jacobian(P,shape)),rr0):
                ct['ambient_mod4']+=1
                out.append({'mask':J,'mode':m,'terms_mod2':P})
                print('MOD4 COMPATIBLE',J,m,flush=True)


    for _ in range(args.tries):
        for X in first_kernel(F0,D0,d,q,K0,rng) or ():
            V=list(system_cols(X).values())
            if len(V)>q:raise AssertionError((J,m,V))
            Z={0}
            for h in V:Z|={y^h for y in Z}
            if len(V)==q:
                exact(Z);continue
            ct['rank_less_than_full_q']+=1
            if len(V)!=q-1:continue
            key=tuple(sorted(Z))
            if key in visited_smaller:continue
            visited_smaller.add(key)
            ct['partial_pairspaces']+=1
            old=sum(len(G.get(v,())) for v in Z)
            seen_coset=set()
            for u in G:
                if u in Z:continue
                Y={u^v for v in Z};z=min(Y)
                if z in seen_coset:continue
                seen_coset.add(z)
                if old+sum(len(G.get(v,())) for v in Y)<args.budget:continue
                ct['candidate_partial_extensions']+=1
                exact(Z|Y)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file');p.add_argument('--samples',type=int,default=10);p.add_argument('--tries',type=int,default=10);p.add_argument('--mode',type=int,default=2);p.add_argument('--seed',type=int,default=2305)
    p.add_argument('--budget',type=int,default=10);p.add_argument('--isotopes',action='store_true')
    a=p.parse_args()
    Q=json.loads((H/a.file).read_text());J=Q.get('remaining',Q.get('not_blocked'))
    rng=Random(a.seed)
    if a.isotopes:J=[i for i,_ in orbits(J,'AT47')[0]]
    J=rng.sample(J,min(a.samples,len(J)));S=read('AT47');R=residual(S,shape,goal);ct=Counter();out=[]
    for i,j in enumerate(J):
        run(S,R,j,a,rng,ct,out);print(i+1,dict(ct),flush=True)
    (H/f'local_outer_pairspace_hunt_{a.seed}_{a.mode}.json').write_text(json.dumps({'counts':ct,'candidates':out},separators=(',',':'))+'\n')
