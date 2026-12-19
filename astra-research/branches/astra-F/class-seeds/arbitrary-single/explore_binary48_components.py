#!/usr/bin/env python3
"""Explore full-size binary48 flip components from new pair-space candidates."""
from via49 import options,combine,key,word,unpack,good
from split_incident_flip import *
from random import Random
from collections import Counter
import argparse

def main(args):
    F=Path(args.input).resolve()
    assert F.parent==H
    C=json.loads(F.read_text())['candidates'];rng=Random(args.seed)
    Y=rng.sample(C,min(len(C),args.tries));seen=set();count=Counter();out=[];r47=[];time0=time.monotonic()
    out_p=H/(F.stem+f'_flip_components_{args.seed}.json')
    for Q in Y:
        T=Q.get('terms_mod2') if isinstance(Q,dict) else Q
        if len(T)!=48:continue
        X0=key(T)
        if X0 in seen:continue
        count['roots']+=1
        R=residual(T,shape,goal);W=BinaryQuotient.build(jacobian(T,shape),4096,R);d=len(W.free)
        D0=[rng.getrandbits(d) for _ in range(160)]
        def cmp(x):return sum(((x&y).bit_count()%2)<<j for j,y in enumerate(D0))
        M=[cmp(x) for x in W.q];rhs=cmp(W.target)
        @lru_cache(maxsize=4000)
        def line(m,a,b):
            ind=[j for j in range(3) if j!=m];X=[0]*3
            X[ind[0]]=a;X[ind[1]]=b
            L=[]
            for j in range(16):
                X[m]=1<<j;L.append(xor_words(M[i] for i in bits(rank1(*X,shape))))
            return tuple(L)
        front={X0:()};seen.add(X0);bounded=False
        for depth in range(1,args.depth+1):
            nxt={}
            for K,L0 in front.items():
                X=list(map(unpack,K));P,Q=options(X)
                for i,j,m,p in P:
                    Y=flip(X,i,j,m,p);A=[t for t in Y if all(t)]
                    if len(A)<48:
                        count['rank47_boundaries']+=1
                        if len(r47)<args.keep47:
                            r47.append({'depth':depth,'terms_mod2':A})
                        continue
                    Z=key(Y)
                    if len(set(Z))<48:
                        A=[t for t in A if A.count(t)%2]
                        assert xor_words(rank1(*t,shape) for t in A)==goal
                        raise RuntimeError({'unexpected_rank_le46':A})
                    if Z in seen or Z in nxt:continue
                    V=list(X[i]);V[p]=X[j][p];other=tuple(V[z] for z in range(3) if z!=m)
                    L=tuple(sorted(set(L0)|{(m,*other)}));nxt[Z]=L
                    count['visited_new']+=1
                    P0=system_cols(u for q in L for u in line(*q))
                    if count['visited_new'] in (1,43,1176,10000):
                        R2=residual(Y,shape,goal);J=list(jacobian(Y,shape))
                        assert member(P0,xor_words(M[j] for j in bits(R^R2)))
                        assert all(member(P0,xor_words(M[j] for j in bits(v))) for v in J)
                    if not member(P0,rhs):continue
                    count['compressed_survivors']+=1
                    if member(system_cols(jacobian(Y,shape)),residual(Y,shape,goal)):
                        print('MOD4 COMPATIBLE',depth,count['visited_new'],flush=True)
                        out.append({'depth':depth,'terms_mod2':Y})
                        out_p.write_text(json.dumps({'counts':count,'candidates':out,'rank47_boundaries':r47},separators=(',',':'))+'\n')
                    if len(nxt)>args.cap:bounded=True;break
                if bounded:break
            seen.update(nxt)
            if bounded:count['cap']+=1;break
            if not nxt:count['closed_roots']+=1;break
            front=nxt
        else:count['depth_limit']+=1
    out_p.write_text(json.dumps({'counts':count,'candidates':out,'rank47_boundaries':r47,'elapsed':time.monotonic()-time0},separators=(',',':'))+'\n')
    print(dict(count),'mod4',len(out),'elapsed',round(time.monotonic()-time0,1),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('--seed',type=int,default=201);p.add_argument('--tries',type=int,default=100);p.add_argument('--depth',type=int,default=8);p.add_argument('--cap',type=int,default=1000);p.add_argument('--keep47',type=int,default=20);main(p.parse_args())
