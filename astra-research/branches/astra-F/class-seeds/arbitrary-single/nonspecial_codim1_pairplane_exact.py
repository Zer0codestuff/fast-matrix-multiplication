#!/usr/bin/env python3
"""Exhaust selected exterior families in codim1 nonspecial pair charts."""
from global_pairspan_plane_rank3 import *
import argparse

def gen(n,m,H0,args):
    S=read(n);A,B,C=[[t[(m+r)%3] for t in S] for r in (1,2,0)]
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
    C0=[S[j][2] for j in range(47)] if n=='AT47' else C
    restore=lambda x:tuple(x[(i-m-1)%3] for i in range(3))
    ct=Counter();out={};seen=set();planes=set()
    @lru_cache(maxsize=120000)
    def support_choices(U,want):
        I=list(bits(U));L=[]
        for J in combinations(I,want):
            if rk(C[j] for j in J)==want-1:L.append(J)
        return L
    @lru_cache(maxsize=120000)
    def fits(J):
        I=list(bits(J));d=len(I)
        if not minchanged<=d<=maximum or rk(C[j] for j in I)!=d-1:return False
        if n=='AT47' and d==8 and (rk(C0[j] for j in I)==7 or any(rk(F[j] for j in I)==8 for F in (A,B,C))):return False
        return True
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
        if W0.bit_count()<minchanged:return
        ct['eligible_planes']+=1
        for V in product(*(subset_buckets(tuple(g)) for g in B)):
            Y=sum((g for g,v in V),());k=len(Y)
            if not 4<=k<=maximum+1:continue # |S|>=3, C labels distinct
            W=xor_words(g[0][2] for g,v in V) if L==3 else 0
            for g,v in V:W|=v
            if W.bit_count()<minchanged:continue
            if limit_low is not None and any(xor_words(t[2] for t in s) not in limit_low for s in product(*(g for g,v in V))):continue
            IX=tuple(bits(W));ct['selected_exterior_sets']+=1
            X0=[sum(1<<j for j,t in enumerate(Y) if t in V[i][0]) for i in range(L)]
            if L==3:X0=[X0[0]^X0[2],X0[1]^X0[2]]
            R={i:sum((t[2]>>i&1)<<j for j,t in enumerate(Y)) for i in IX}
            if rk(X0+list(R.values()))!=k:continue
            for J in support_choices(W,k-1):
                u=solve_system(X0+[R[i] for i in J],[0,0]+[C[i] for i in J],k)
                if u is None or not all(u):continue
                ch={i:xor_words(u[j] for j in bits(R[i])) for i in IX}
                if sum(d==C[i] for i,d in ch.items())!=k-1:continue # no invisible in Hdim=48
                mask=sum(1<<i for i,d in ch.items() if d)
                assert all(ch[i]==C[i] for i in J)
                if not fits(mask):continue
                T1=[restore((a,b,c)) for (a,b,_),c in zip(Y,u)]
                T1 += [restore((a,b,c^ch.get(i,0))) for i,(a,b,c) in enumerate(zip(A,B,C)) if c^ch.get(i,0)]
                T=tuple(sorted(T1))
                if T in seen:continue
                seen.add(T);assert len(T)==48 and xor_words(rank1(*x,shape) for x in T)==goal
                rr=residual(T,shape,goal)
                lift=member(system_cols(jacobian(T,shape)),rr)
                ct['binary48']+=1;ct['mod4']+=lift
                o={'terms_mod2':T,'changed':mask,'missing':J,'quotient_groups':[len(g) for g,v in V],'mod4':lift}
                out[str(T)]=o
                if lift:print('MOD4 COMPATIBLE',n,m,mask,J,flush=True)
    if args.one47:
        for q,G0 in G.items():
          for L,scope in subset_buckets(tuple(G0)):
            k=len(L)
            if k<3 or scope.bit_count()<k:continue
            R={i:sum((t[2]>>i&1)<<j for j,t in enumerate(L)) for i in bits(scope)}
            Q0=(1<<k)-1
            if rk([Q0]+list(R.values()))!=k:continue
            for J in combinations(R,k):
                if rk(C[i] for i in J)!=k-1:continue
                rr=[Q0];cc=[0]
                for i in J:
                    if rk(rr+[R[i]])>len(rr):rr.append(R[i]);cc.append(C[i])
                u=solve_system(rr,cc,k)
                if u is None or not all(u):continue
                d={i:xor_words(u[j] for j in bits(R[i])) for i in R}
                if {i for i in d if d[i]==C[i]}!=set(J):continue
                T1=[restore((a,b,c)) for (a,b,_),c in zip(L,u)]
                T1 += [restore((a,b,c^d.get(i,0))) for i,(a,b,c) in enumerate(zip(A,B,C)) if c^d.get(i,0)]
                T=tuple(sorted(T1))
                if T in seen:continue
                seen.add(T);assert len(T)==47 and xor_words(rank1(*x,shape) for x in T)==goal
                ct['binary47']+=1
                out[str(T)]={'terms_mod2':T,'changed':sum(1<<i for i,v in d.items() if v),'missing':J,'quotient_groups':[k],'signature':signature(T)}
        print(n,m,'rank47 one coset complete',dict(ct),flush=True)
    if args.r3:
        R3=[u for u,r in H0['masks'] if r==3 and u.bit_count()<=maximum]
        for u in R3:
          for U in triples(u):
            U=sorted(U);Q=tuple(t[0] for t in U)
            if Q in planes:continue
            B0=[buckets(*x) for x in U]
            check(Q,B0)
        print(n,m,'rank3 complete',len(R3),dict(ct),flush=True)
    if args.r2:
        K={u:r for u,r in H0['masks'] if r<=2};K[0]=0
        R2=[u for u in sorted(K) if u.bit_count()<=maximum]
        terms=[(q,*t) for q,g in G.items() for t in g]
        for u in R2:
          z=xor_words(D0[i] for i in bits(u));aa,bb=axes(z)
          A0={xor_words(aa[j] for j in bits(k)) for k in range(1<<len(aa))}
          B0={xor_words(bb[j] for j in bits(k)) for k in range(1<<len(bb))}
          for q,a,b,f in terms:
            if len(aa)==2 and a not in A0 and b not in B0:continue
            M=z^mat(a,b);X,Y=axes(M)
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
        # A rank1-only bucket can have at most three points and support union <=2;
        # every rank2 bucket has support <=5 for AT47 (verified bound below).
        # Thus a wide >=8 case requires rank2 in both active cosets.
        assert minchanged>=8
        entries=[]
        for q,g in G.items():
            w=0
            for _,_,v in g:w|=g[0][2]^v
            assert w.bit_count()<=5
            entries.append((q,g,w))
        for (q,A0,u),(s,B0,v) in combinations(entries,2):
            if (u|v).bit_count()<minchanged:continue
            check((q,s),(A0,B0))
        print(n,m,'2 active complete',dict(ct),flush=True)
    return {'name':n,'mode':m,'counts':ct,'candidates':list(out.values())}
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seed-name',default='AT47')
    p.add_argument('--mode',default=0,type=int)
    p.add_argument('--min-changed',default=8,type=int)
    p.add_argument('--max-changed',default=8,type=int)
    p.add_argument('--one47',action='store_true')
    p.add_argument('--r3',action='store_true')
    p.add_argument('--r2',action='store_true')
    p.add_argument('--two',action='store_true')
    p.add_argument('--tag',default='trial')
    args=p.parse_args()
    Q=json.loads((H/'all_15_pairspan_rank3.json').read_text())
    W=next(x for x in Q if (x['name'],x['mode'])==(args.seed_name,args.mode))
    assert W['complete'] and sum(r==1 for u,r in W['masks'])==47
    X=gen(args.seed_name,args.mode,W,args)
    (H/(f'nonspecial_codim1_pairplane_exact_{args.seed_name}_{args.mode}_{args.tag}.json')).write_text(json.dumps(X,separators=(',',':'))+'\n')
