#!/usr/bin/env python3
"""Positive hunt in two-coset planes of a known rank49 pairspace."""
from pair49_shrink import *
def gen(S,n,m,H0,args):
    A,B,C=[[t[(m+r)%3] for t in S] for r in (1,2,0)]
    D0=[sum(b<<(16*i) for i in bits(a)) for a,b in zip(A,B)]
    P0={a:b for a,b in zip(A,B)};P1={b:a for a,b in zip(A,B)}
    W={}
    for i,x in enumerate(D0):
        z=1<<i
        while x:
            k=x.bit_length()-1
            if k not in W:W[k]=(x,z);break
            y,u=W[k];x^=y;z^=u
        assert x
    pivots=sorted(W,reverse=True)
    def mat(a,b):return sum(b<<(16*i) for i in bits(a))
    @lru_cache(maxsize=180000)
    def quo(a,b):
        x=mat(a,b);z=0
        for k in pivots:
            if x>>k&1:u,v=W[k];x^=u;z^=v
        return x,z
    def rank1(x):
        V=[(x>>(16*j))&65535 for j in range(16)];S=set(V)-{0}
        if len(S)!=1:return None
        return sum(1<<j for j,v in enumerate(V) if v),next(iter(S))
    def axes(x):
        V=[(x>>(16*j))&65535 for j in range(16)]
        Y=[sum(((v>>j)&1)<<i for i,v in enumerate(V)) for j in range(16)]
        return list(system_cols(Y).values()), list(system_cols(V).values())
    G={}
    for u,r in H0['masks']:
      if r==2:
        x=xor_words(D0[i] for i in bits(u));aa,bb=axes(x)
        assert len(aa)==len(bb)==2
        for a,b in product((*aa,aa[0]^aa[1]),(*bb,bb[0]^bb[1])):
            if rank1(x^mat(a,b)) is None:continue
            q,k=quo(a,b)
            if q:G.setdefault(q,set()).add((a,b,k))
    def buckets(q,k,a,b):
        V=set(G.get(q,[(a,b,k)]))
        for x,y,z in list(V):
            for u,v in [(x,y^P0.get(x,0)),(x^P1.get(y,0),y)]:
                if u and v:
                    s,w=quo(u,v);assert s==q,(n,m,q,k,a,b,x,y,z,u,v,s,w,quo(x,y),P0.get(x),P1.get(y))
                    V.add((u,v,w))
        return sorted(V)
    def triples(u):
        x=xor_words(D0[i] for i in bits(u))
        AA,_=axes(x);assert len(AA)==3
        cc={xor_words(a for j,a in enumerate(AA) if i>>j&1):i for i in range(8)}
        V=[(x>>(16*j))&65535 for j in range(16)]
        Y=[sum((v>>j&1)<<i for i,v in enumerate(V)) for j in range(16)]
        BB=[sum((cc[y]>>k&1)<<j for j,y in enumerate(Y)) for k in range(3)]
        for pp in combinations(range(1,8),3):
            if len(system_cols(pp))!=3:continue
            aa=[xor_words(a for j,a in enumerate(AA) if i>>j&1) for i in pp]
            co={xor_words(a for j,a in enumerate(pp) if i>>j&1):i for i in range(8)}
            bb=[xor_words(BB[j] for j in range(3) if co[1<<j]>>k&1) for k in range(3)]
            U=[(*quo(a,b),a,b) for a,b in zip(aa,bb)]
            assert xor_words(mat(a,b) for _,_,a,b in U)==x
            if all(q for q,k,a,b in U) and len({q for q,k,a,b in U})==3:yield U
    # Quotient buckets with rank2 differences are all in G; complete their
    # rank1 adjacencies, then add all remaining buckets of size>=2 when needed.
    for q,g in list(G.items()):
        G[q]=buckets(q,*[next(iter(g))[i] for i in (2,0,1)])
    rk=lambda X:len(system_cols(X))
    maximum=args.max_changed
    minchanged=args.min_changed
    C0=C
    restore=lambda x:tuple(x[(i-m-1)%3] for i in range(3))
    ct=Counter();out={};seen=set();planes=set()
    @lru_cache(maxsize=120000)
    def support_choices(U,want):
        I=list(bits(U));L=[]
        for J in combinations(I,want):
            if rk(C[j] for j in J)<=want-3:L.append(J)
        return L
    def fits(J):
        I=list(bits(J));d=len(I)
        return minchanged<=d<=maximum and rk(C[j] for j in I)<=d-3
    @lru_cache(maxsize=120000)
    def subset_buckets(U):
        out=[]
        for size in range(1,len(U)+1):
          for L in combinations(U,size):
            f=L[0][2]
            v=0
            for _,_,x in L:v|=x^f
            out.append((L,v))
        return out
    @lru_cache(maxsize=120000)
    def admissible(W):return W.bit_count()>=minchanged and rk(C[i] for i in bits(W))<=W.bit_count()-3
    def check(Q,B,limit_low=None):
        key=tuple(Q)
        if key in planes:return
        planes.add(key);ct['planes']+=1
        L=len(B);assert L in (2,3) and len(set(Q))==L
        if L==3:assert not xor_words(Q)
        W0=0
        for g in B:
            for a,b,k in g:W0|=k^g[0][2]
        if L==3:W0|=xor_words(g[0][2] for g in B)
        if not admissible(W0):return
        ct['eligible_planes']+=1
        for V in product(*(subset_buckets(tuple(g)) for g in B)):
            Y=sum((g for g,v in V),());k=len(Y)
            if not 5<=k<=maximum+1:continue # |S|>=3, C labels distinct
            W=xor_words(g[0][2] for g,v in V) if L==3 else 0
            for g,v in V:W|=v
            if not admissible(W):continue
            if limit_low is not None and any(xor_words(t[2] for t in s) not in limit_low for s in product(*(g for g,v in V))):continue
            IX=tuple(bits(W));ct['selected_exterior_sets']+=1
            X0=[sum(1<<j for j,t in enumerate(Y) if t in V[i][0]) for i in range(L)]
            if L==3:X0=[X0[0]^X0[2],X0[1]^X0[2]]
            R={i:sum((t[2]>>i&1)<<j for j,t in enumerate(Y)) for i in IX}
            if rk(X0+list(R.values()))!=k:continue
            for n_omit in range(k+1,W.bit_count()+1):
             for J in support_choices(W,n_omit):
                r=list(X0);rhs0=[0,0]
                for i in J:
                    if rk(r+[R[i]])>len(r):r.append(R[i]);rhs0.append(C[i])
                if len(r)!=k:continue
                u=solve_system(r,rhs0,k)
                if u is None or not all(u):continue
                ch={i:xor_words(u[j] for j in bits(R[i])) for i in IX}
                if sum(d==C[i] for i,d in ch.items())!=n_omit:continue
                mask=sum(1<<i for i,d in ch.items() if d)
                if not all(ch[i]==C[i] for i in J):continue
                if not fits(mask):continue
                T1=[restore((a,b,c)) for (a,b,_),c in zip(Y,u)]
                T1 += [restore((a,b,c^ch.get(i,0))) for i,(a,b,c) in enumerate(zip(A,B,C)) if c^ch.get(i,0)]
                T=tuple(sorted(T1))
                if T in seen:continue
                seen.add(T);assert len(T)==49+k-n_omit<=48 and xor_words(rank1(*x,shape) for x in T)==goal
                rr=residual(T,shape,goal)
                lift=member(system_cols(jacobian(T,shape)),rr)
                ct['binary48']+=1;ct['mod4']+=lift
                o={'terms_mod2':T,'changed':mask,'missing':J,'quotient_groups':[len(g) for g,v in V],'mod4':lift}
                out[str(T)]=o
                if lift:print('MOD4 COMPATIBLE',n,m,mask,J,flush=True)
    if args.r3:
        R3=[u for u,r in H0['masks'] if r==3 and u.bit_count()<=maximum]
        rng=Random(args.seed)
        if args.sample:R3=rng.sample(R3,min(len(R3),args.sample))
        for u in R3:
          for U in triples(u):
            U=sorted(U);Q=tuple(t[0] for t in U)
            if Q in planes:continue
            B0=[buckets(*x) for x in U]
            check(Q,B0)
        print(n,m,'rank3 enumeration',len(R3),dict(ct),flush=True)
    if args.r2:
        K={u:r for u,r in H0['masks'] if r<=2};K[0]=0
        R2=[u for u in sorted(K) if u.bit_count()<=maximum]
        terms=[(q,*t) for q,g in G.items() for t in g]
        TA=defaultdict(set);TB=defaultdict(set)
        for ii,(q,a,b,f) in enumerate(terms):TA[a].add(ii);TB[b].add(ii)
        for u in R2:
          z=xor_words(D0[i] for i in bits(u));aa,bb=axes(z)
          A0={xor_words(aa[j] for j in bits(k)) for k in range(1<<len(aa))}
          B0={xor_words(bb[j] for j in bits(k)) for k in range(1<<len(bb))}
          if len(aa)==2:
            index=set().union(*(TA[x] for x in A0),*(TB[x] for x in B0))
          else:index=range(len(terms))
          for ii in index:
            q,a,b,f=terms[ii]
            M=z^mat(a,b)
            if len(aa)==1:
                if aa[0]==a or bb[0]==b:continue
                X,Y=(a,aa[0]),(b,bb[0])
            else:
                X,Y=axes(M)
                if len(X)!=2:continue
            for i,j in product((*X,X[0]^X[1]),(*Y,Y[0]^Y[1])):
                L=rank1(M^mat(i,j))
                if L is None or (i,j)>L:continue
                s,g=quo(i,j);t,k=quo(*L)
                if not s or not t or s==t or s==q or t==q:continue
                U=sorted(((q,f,a,b),(s,g,i,j),(t,k,*L)));Q=tuple(v[0] for v in U)
                if Q in planes:continue
                check(Q,[buckets(*v) for v in U],K)
        print(n,m,'rank2 opposite complete',len(R2),dict(ct),flush=True)
    if args.two:
        entries=[]
        for q,g in G.items():
            w=0
            for _,_,v in g:w|=g[0][2]^v
            entries.append((q,g,w))
        for (q,A0,u),(s,B0,v) in combinations(entries,2):
            if not admissible(u|v):continue
            check((q,s),(A0,B0))
        if args.heavy_two_only:
            print(n,m,'2 active heavy-heavy complete',dict(ct),flush=True)
            return {'name':n,'mode':m,'counts':ct,'candidates':list(out.values())}
        # If both buckets have no rank2 difference, each contributes at
        # most one native coordinate. Otherwise thin buckets are precisely
        # the two rank-one parts of a native rank-one dyad.
        needs=defaultdict(list)
        for q,g,u in entries:
            if u.bit_count()-rk(C[i] for i in bits(u))<2:continue
            for j in range(len(C)):
                if admissible(u|(1<<j)):
                    needs[j].append((q,g))
        print(n,m,'thin support atlas',[(j,len(L)) for j,L in sorted(needs.items())],flush=True)
        for j,L in sorted(needs.items()):
          for v in range(1,65536):
            for x,y,z,t in [(A[j],v,A[j],v^B[j]),(v,B[j],v^A[j],B[j])]:
                if not all((x,y,z,t)) or (x,y)>(z,t):continue
                q,u=quo(x,y)
                if not q or q in G:continue
                q0,w=quo(z,t);assert q0==q and u^w==1<<j
                thin=((x,y,u),(z,t,w))
                for s,g in L:
                    if q!=s:check((s,q),(g,thin))
        print(n,m,'2 active complete',dict(ct),flush=True)
    return {'name':n,'mode':m,'counts':ct,'candidates':list(out.values())}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--index',default=0,type=int)
    p.add_argument('--mode',default=0,type=int)
    p.add_argument('--min-changed',default=6,type=int)
    p.add_argument('--max-changed',default=17,type=int)
    p.add_argument('--r3',action='store_true')
    p.add_argument('--r2',action='store_true')
    p.add_argument('--sample',default=0,type=int)
    p.add_argument('--seed',default=201,type=int)
    p.add_argument('--two',action='store_true');p.add_argument('--heavy-two-only',action='store_true')
    p.add_argument('--tag',default='trial');p.add_argument('--nested',type=int,default=0)
    args=p.parse_args()
    i=args.index
    if args.nested:
        S=json.loads((H/f'strassen_nested_seed49_{args.nested}.json').read_text())[i]['terms_mod2']
    else:
        F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines()
        S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    m=args.mode;A,B=[[t[(m+j)%3] for t in S] for j in (1,2)]
    inp=' '.join(map(str,A+B))+chr(10)
    Z=subprocess.run([str(H/'pair49_rank3.run'),'10000000','49'],input=inp,encoding='utf-8',capture_output=True,check=True)
    hh,ss,*L=Z.stdout.splitlines();assert int(ss.split()[2])<10000000
    masks=[list(map(int,l.split())) for l in L]
    assert sorted(u for u,rk in masks if rk==1)==[1<<i for i in range(49)]
    X=gen(S,str(i),m,{'masks':masks},args)
    name=f'pair49_escape_plane_{i}_{m}_{args.tag}' if not args.nested else f'strassen_nested_pair_plane_{args.nested}_{i}_{m}_{args.tag}'
    (H/(name+'.json')).write_text(json.dumps(X,separators=(',',':'))+chr(10))
