#!/usr/bin/env python3
"""Try positive escape from the isolated affine rank48 frame via rank49 walks."""
from global_pairspan_switches import *
from via49 import options,combine,key,word,unpack,good
import argparse

def main(args):
    n=args.n;S=read(n);R=residual(S,shape,goal);W=BinaryQuotient.build(jacobian(S,shape),4096,R);d=len(W.free)
    rng=Random(args.seed);D=[rng.getrandbits(d) for _ in range(640)]
    red=lambda x:sum(((x&y).bit_count()%2)<<j for j,y in enumerate(D))
    M=[red(v) for v in W.q];rhs=red(W.target)
    assert rhs
    G=next(g for g in json.loads((H/'global_pairspan_switches.json').read_text()) if g['name']==n)
    m=G['mode'];a,b=(m+1)%3,(m+2)%3
    ext=list(G['extra']);basepair={tuple(t[j] for j in (a,b)) for t in S}|{tuple(ext)}
    L0={t[m] for t in S}|{0}
    def code(k,T):return (k,word(T)&~(65535<<(16*k)))
    @lru_cache(maxsize=60000)
    def line(h):
        k,z=h;V=list(unpack(z));out=[]
        for i in range(16):
            V[k]=1<<i
            out.append(xor_words(M[j] for j in bits(rank1(*V,shape))))
        return tuple(out)
    def slices(x):
        Q=[0]*3;Q[m]=x
        X=[]
        for i,j in product(range(16),repeat=2):
            Q[a]=1<<i;Q[b]=1<<j
            X.append(xor_words(M[k] for k in bits(rank1(*Q,shape))))
        return system_cols(X)
    # Incrementally add columns to a base slice Gaussian echelon.
    def more(P,columns):
        Q=dict(P)
        for x in columns:
            while x:
                k=x.bit_length()-1
                if k not in Q:Q[k]=x;break
                x^=Q[k]
        return Q
    C=Counter();seen=set();T0=time.monotonic();out=[]
    for e in range(args.tries):
        v,w=rng.sample(S,2);x=rng.choice((rng.randrange(1,65536),v[m]^w[m],v[m]^(1<<rng.randrange(16)),w[m]^(1<<rng.randrange(16))))
        if x in L0:continue
        X=[list(t) for t in S]
        for t in X:t[m]^=x
        Z=[0]*3;Z[m]=x;Z[a],Z[b]=ext;X.append(Z)
        if e%101==0:assert xor_words(rank1(*t,shape) for t in X)==goal
        C['frames']+=1
        P=slices(x);K0=key(X);V0=set(K0)
        for rep in range(args.restarts):
            i,j=rng.sample(range(48),2);f=rng.randrange(3)
            z=X[j][f]
            if z==X[i][f]:continue
            Y=list(X);A=list(Y[i]);B=list(A);A[f]=z;B[f]^=z;Y[i]=A;Y.append(B)
            Es={code(g,A) for g in range(3) if g!=f};hist={key(Y)}
            for step in range(1,args.depth+1):
                U,J=options(Y);rng.shuffle(U);moves=[]
                for p,q,k,g in U[:32]:
                    if J[p,q]!=1:continue
                    Z0=flip(Y,p,q,k,g);K=key(Z0)
                    if K in hist or len(set(K))!=49:continue
                    T=list(Y[p]);T[g]=Y[q][g]
                    moves.append((len(set(K)&V0)+rng.random()*2,K,Z0,code(k,T)))
                if not moves:break
                _,K,Y,h=min(moves,key=lambda v:v[0]);hist.add(K);Es.add(h);C['flips49']+=1
                U,J=options(Y)
                for (p,q),s in J.items():
                    if s!=2:continue
                    f=next(g for g in range(3) if Y[p][g]!=Y[q][g])
                    V=combine(Y,p,q,f);K=key(V)
                    if len(set(K))!=48 or K in seen or K==K0:continue
                    seen.add(K);C['endpoints']+=1
                    if all((t[a],t[b]) in basepair for t in V):
                        C['same_pairspan']+=1;continue
                    d=48-len(V0.intersection(K));C['moved_'+str(d)]+=1
                    E=more(P,(u for g in Es for u in line(g)))
                    if C['endpoints'] in (1,43,1176):
                        R2=residual(V,shape,goal)
                        assert member(E,xor_words(M[j] for j in bits(R^R2)))
                        assert all(member(E,xor_words(M[j] for j in bits(u))) for u in jacobian(V,shape))
                    if not member(E,rhs):continue
                    C['compressed_candidates']+=1
                    R2=residual(V,shape,goal)
                    if member(system_cols(jacobian(V,shape)),R2):
                        C['mod4_candidates']+=1;out.append({'terms_mod2':V,'walk':step,'parameter':x})
                        print('MOD4 CANDIDATE',x,step,flush=True)
                        (H/f'{n}_global_frame_via49_{args.seed}.json').write_text(json.dumps({'counts':C,'candidates':out},separators=(',',':'))+'\n')
    print(n,dict(C),'seconds',round(time.monotonic()-T0,1),flush=True)
    (H/f'{n}_global_frame_via49_{args.seed}.json').write_text(json.dumps({'counts':C,'candidates':out,'seconds':time.monotonic()-T0},separators=(',',':'))+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n');p.add_argument('--seed',type=int,default=201);p.add_argument('--tries',type=int,default=150);p.add_argument('--depth',type=int,default=18);p.add_argument('--restarts',type=int,default=10);main(p.parse_args())
