"""Nonlinear span mutation: annex a rank-one line, then a short target-annihilating hyperplane cut."""
from binary312_all_pair_segre_mixed_replay import *
from random import Random
from time import monotonic
from heapq import heappush,heappop

def laws(T,w):
    n=len(T);D=defaultdict(list)
    for i,x in enumerate(T):D[x].append(i)
    E=set()
    for i in D[0]:E.add(1<<i)
    for L in D.values():
        for i,j in combinations(L,2):E.add((1<<i)|(1<<j))
    if w<3:return E
    L=defaultdict(list)
    for i,j in combinations(range(n),2):
        x=T[i]^T[j];c=(1<<i)|(1<<j);L[x].append(c)
        for k in D.get(x,()):
            if k>j:E.add(c|(1<<k))
    if w<4:return E
    for A in L.values():
        for u,v in combinations(A,2):
            if not u&v:E.add(u|v)
    if w>=5:
        J=defaultdict(list)
        for i,j,k in combinations(range(n),3):
            x=T[i]^T[j]^T[k];c=(1<<i)|(1<<j)|(1<<k);J[x].append(c)
            for u in L.get(x,()):
                if not u&c:E.add(u|c)
        if w>=6:
            for U in J.values():
                for x,y in combinations(U,2):
                    if not x&y:E.add(x|y)
    return E

def analyze(V,R,N,w,allow_shift=True):
    dim=len(N)
    base=Dep.Quotient([V[j]for j in N])
    pC=[base.reduce(v)for v in V];pR=[base.reduce(r)for r in R]
    assert not any(q for q,r in pR)
    target=[s for q,s in pR]
    opposite=[sum((v>>j&1)<<i for i,v in enumerate(target))for j in range(dim)]
    if not all(opposite):
        K=[N[j]for j in range(dim)if opposite[j]]
        assert span_has(Linear(V[j]for j in K).p,R)
        return K,[],0
    S=laws(opposite,w);J=defaultdict(list)
    for j,(r,c) in enumerate(pC):J[r].append((c,j))
    U=J.pop(0)
    # Work in the quotient by untouched basis columns. Keeping only the short
    # cut support and the newly annexed outside coordinate limits small rank tests.
    seen=set();moves=[];lN=set(N);old_members=len(U)
    def compressed(c,ix):return sum((c>>j&1)<<i for i,j in enumerate(ix))
    for f in sorted(S,key=int.bit_count):
        I=list(bits(f));b=len(I)
        K0=Linear();base_choice=[]
        O=[N[i]for i in range(dim)if not(f>>i&1)]
        for c,j in U:
            if (c&f).bit_count()%2:continue
            u=compressed(c,I)
            if K0.push(u):base_choice.append(j)
        R0=[compressed(x,I)for x in target]
        if span_has(K0.p,R0):
            K=sorted(O+base_choice);assert len(K)<dim
            return K,[],old_members
        if not allow_shift:continue
        for r,P in J.items():
            for e in (0,1):
                Q=Linear(n=K0);new_choice=[]
                for c,j in P:
                    if ((c&f).bit_count()%2)!=e:continue
                    u=compressed(c,I)|(1<<b)
                    if Q.push(u):new_choice.append(j)
                if not new_choice or not span_has(Q.p,R0):continue
                N0=sorted(O+base_choice+new_choice)
                if len(N0)<dim:
                    assert span_has(Linear(V[j]for j in N0).p,R)
                    return N0,[],old_members
                # A functional/coset pair uniquely identifies the moved span from current N
                # even if several bases have that span.
                if (f,r,e) in seen:continue
                seen.add((f,r,e));moves.append((N0,len(base_choice),len(new_choice),len(P),b))
    return None,moves,old_members

def sparse_walk(V,R,N,opt):
    rng=Random(opt.seed);limit=monotonic()+opt.limit
    best=0;Q=[];vseen=set();R0=len(N);n=0;nod=0
    heappush(Q,(0.,n,N))
    while Q and n<opt.nodes and monotonic()<limit:
        _,j0,W=heappop(Q)
        key=tuple(sorted(Linear(V[j]for j in W).p.values()))
        # canonicalize RREF to share visited space among different bases
        J=Linear(V[j]for j in W).p
        for i in sorted(J):
            v=J[i]
            for k in sorted(j for j in J if j>i):
                if J[k]>>i&1:J[k]^=v
        key=tuple(sorted(J.values()))
        if key in vseen:continue
        vseen.add(key);n+=1
        K,moves,inside=analyze(V,R,W,opt.weight)
        if K is not None:
            assert len(K)<R0 and span_has(Linear(V[j]for j in K).p,R)
            return K,dict(visited=n,max_inside=best,elapsed=opt.limit-(limit-monotonic()))
        best=max(best,inside)
        if n%10==0 or n==1:print('walk',n,len(Q),len(moves),inside,best,flush=True)
        for k,a,b,g,w in moves:
            nod+=1
            if len(Q)>5000 and rng.random()>.05:continue
            heappush(Q,(-g-.2*b+.2*w+rng.random()*7,nod,k))
    return None,dict(visited=n,max_inside=best,elapsed=opt.limit-(limit-monotonic()))

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--mode',default='seven')
    P.add_argument('--axis',type=int,required=True);P.add_argument('--limit',type=int,default=80);P.add_argument('--dim',type=int,default=0)
    P.add_argument('--weight',type=int,default=4);P.add_argument('--nodes',type=int,default=10000);P.add_argument('--seed',type=int,default=2017);opt=P.parse_args()
    A=load_all()[0];h=opt.axis
    Q=[tuple(map(int,l.split()))for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.in').read_text().splitlines()[1:]]
    assert Q[:313]==A
    more={}
    for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.txt').read_text().splitlines():
        p,q,*L=map(int,l.split());z=sum(c<<(64*j)for j,c in enumerate(L));more[z]=p,q
    J=sorted(comp_of(more,len(Q)),key=len,reverse=True)
    records=[]
    for I in J:
        if len(I)<15 or(opt.dim and len(I)!=opt.dim):continue
        L={i:j for j,i in enumerate(I)}
        def tr(c):return sum(1<<L[j]for j in bits(c))
        C=[c for c in more if c.bit_length()-1 in L];V=[tr(c)for c in C]
        T=[A[i][h]if i<313 else 0 for i in I];R=[sum((v>>j&1)<<i for i,v in enumerate(T))for j in range(D[h])]
        k=sum(j<313 for j in I);target_rank=len(Linear(R).p)
        if k<=target_rank:continue
        K=[j for j,c in enumerate(C)if c.bit_count()==1 and c.bit_length()<=313]
        assert len(K)==k
        args=dict(axis=h,dim=len(I),dyads=len(C),target_rank=target_rank,baseline=k)
        print('before',args,flush=True)
        sel,st=sparse_walk(V,R,K,opt)
        args.update(status=(None if sel is None else True),progress=st)
        print('after',args,flush=True)
        if sel is not None:
            W=[C[j]for j in sel]; B=build(W,list(range(D[h])),h,T,L)
            insert=[]
            for z,c in zip(B,W):
                if not z:continue
                q=[0,0,0];q[h]=z;q[(h+1)%3],q[(h+2)%3]=more[c];insert.append(tuple(q))
            F=reduce([A[i]for i in range(313)if i not in L]+insert)
            assert len(F)<313 and exact(F)==target
            args.update(new_rank=len(F),witness=sorted(F),modified=[i for i in I if i<313],replacement=insert)
            print('FOUND',len(F),flush=True)
        records.append(args)
        opt.output.write_text(json.dumps(records,indent=2)+'\n')
        if sel is not None:break
