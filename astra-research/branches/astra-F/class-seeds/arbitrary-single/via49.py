#!/usr/bin/env python3
"""Positive hunt: interact two splits at 49, then merge to a new binary 48 and test lift."""
from split_incident_flip import *
from split_flip_component import word,unpack,key,good,MASK
from collections import Counter,defaultdict
import argparse
def options(S):
    buckets=[defaultdict(list) for _ in range(3)]
    for j,t in enumerate(S):
        for m,v in enumerate(t):buckets[m][v].append(j)
    F=[];G=Counter()
    for m,D in enumerate(buckets):
        for ix in D.values():
            for i,j in combinations(ix,2):
                G[i,j]+=1
                F.extend((i,j,m,p) for p in range(3) if p!=m)
    return F,G
def combine(S,j,k,f):
    X=S[:];X[j]=list(X[j]);X[j][f]^=X[k][f]
    X.pop(k)
    return X
def main(args):
    n=args.n;S=read(n);R=residual(S,shape,goal);Q=BinaryQuotient.build(jacobian(S,shape),4096,R);d=len(Q.free)
    rng=Random(args.seed);D0=[rng.getrandbits(d) for _ in range(args.dual)]
    proj=lambda x:sum(((x&y).bit_count()%2)<<j for j,y in enumerate(D0))
    M=[proj(x) for x in Q.q];rhs=proj(Q.target)
    assert rhs
    def code(m,T):return (m,word(T)&~(MASK<<(16*m)))
    @lru_cache(maxsize=40000)
    def line(c):
        m,a=c;p=list(unpack(a));L=[]
        for i in range(16):
            p[m]=1<<i
            L.append(xor_words(M[k] for k in bits(rank1(*p,shape))))
        return tuple(L)
    @lru_cache(maxsize=60000)
    def term(w):return rank1(*unpack(w),shape)
    def endpoint(K):
        cur=set(K);lo=0;hi=R
        for w in orig-cur:
            x=term(w);hi^=lo&x;lo^=x
        for w in cur-orig:
            x=term(w);hi^=(~lo)&x;lo^=x
        assert not lo
        L=system_cols(x for w in cur-orig for c in (code(m,unpack(w)) for m in range(3)) for x in line(c))
        return hi,member(L,xor_words(M[i] for i in bits(hi)))
    t0=time.monotonic();ct=Counter();seen=set();orig=set(map(word,S));best=47;out=[]
    for it in range(args.tries):
        j,k=rng.sample(range(47),2);f,g=rng.randrange(3),rng.randrange(3)
        if f==g:
            z=rng.randrange(47)
            pool=[S[z][f],S[j][f]^S[z][f],S[k][f]^S[z][f],rng.randrange(1,65536)]
            A=rng.choice(pool);B=A
        else:
            z,y=rng.randrange(47),rng.randrange(47)
            A=rng.choice([S[z][f],S[j][f]^S[z][f],S[k][f],S[j][f]^S[k][f]])
            B=rng.choice([S[y][g],S[k][g]^S[y][g],S[j][g],S[k][g]^S[j][g]])
        if A in (0,S[j][f]) or B in (0,S[k][g]):continue
        X=list(S);P=list(X[j]);q=list(P);P[f]=A;q[f]^=A;X[j]=P;X.append(q)
        U=list(X[k]);v=list(U);U[g]=B;v[g]^=B;X[k]=U;X.append(v)
        Es={code(m,P) for m in range(3) if m!=f}|{code(m,U) for m in range(3) if m!=g}
        if len(set(map(word,X)))!=49:continue
        walk={key(X)};ct['start']+=1
        for depth in range(1,args.depth+1):
            F,G=options(X);rng.shuffle(F);picks=[]
            for x,y,m,p in F[:max(8,args.look)]:
                if G[x,y]!=1:continue
                Y=flip(X,x,y,m,p)
                K=key(Y)
                if K in walk or not all(good(t) for t in (word(Y[x]),word(Y[y]))) or len(set(K))!=49:continue
                E=list(X[x]);E[p]=X[y][p]
                rank= len(orig.intersection(K)) + (rng.random()*2.75 if args.greedy else 0)
                picks.append((rank,K,Y,code(m,E)))
                if not args.greedy:break
            if not picks:break
            _,K,X,e=min(picks,key=lambda a:a[0]);Es.add(e);walk.add(K)
            ct['rank49_flip']+=1
            F,G=options(X)
            for (a,b),c in G.items():
                if c!=2:continue
                ax=next(z for z in range(3) if X[a][z]!=X[b][z]);Y=combine(X,a,b,ax);K=key(Y)
                if K in seen or len(set(K))!=48:continue
                seen.add(K);ct['endpoint']+=1
                overlap=len(orig.intersection(K));best=min(best,overlap);ct['overlap_'+str(overlap)]+=1
                L=None if args.direct else system_cols(x for c in Es for x in line(c))
                if ct['endpoint'] in (1,43,1176,10000):
                    if L is None:L=system_cols(x for c in Es for x in line(c))
                    re=residual(Y,shape,goal)
                    assert member(L,xor_words(M[i] for i in bits(re^R)))
                    assert all(member(L,xor_words(M[i] for i in bits(t))) for t in jacobian(Y,shape))
                if args.direct:
                    rr,fit=endpoint(K)
                    if ct['endpoint'] in (1,43,1176,10000):assert rr==residual(Y,shape,goal)
                    if not fit:continue
                else:
                    if not member(L,rhs):continue
                    rr=residual(Y,shape,goal)
                ct['compressed_candidates']+=1
                J=list(jacobian(Y,shape))
                if member(system_cols(J),rr):
                    ct['exact_mod4']+=1;out.append({'terms_mod2':Y,'episode':it,'depth49':depth,'overlap':overlap})
                    print('MOD4 CANDIDATE',n,it,depth,'overlap',overlap,flush=True)
                    path=H/f'{n}_via49_{args.seed}.json';path.write_text(json.dumps({'counts':ct,'candidates':out},separators=(',',':'))+'\n')
    path=H/f'{n}_via49_{args.seed}.json';path.write_text(json.dumps({'counts':ct,'candidates':out,'tries':args.tries,'minimum_overlap':best,'seconds':time.monotonic()-t0},separators=(',',':'))+'\n')
    print(n,dict(ct),'minimum overlap',best,'sec',round(time.monotonic()-t0,2),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n');p.add_argument('--seed',type=int,default=201);p.add_argument('--tries',type=int,default=3000);p.add_argument('--depth',type=int,default=8);p.add_argument('--look',type=int,default=20);p.add_argument('--dual',type=int,default=320);p.add_argument('--direct',action='store_true');p.add_argument('--greedy',action='store_true');main(p.parse_args())
