#!/usr/bin/env python3
"""Exhaust rank-one C-contraction of weight three under forced projection policies."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from collections import Counter
from functools import lru_cache
import argparse,json,time
from residual_release5_rank1_multi_conditional import bdim,maps,admits,S
from residual_release5_rank1_contraction_support import outer_word,rank_cut
from residual_structure import rank,xor_words
D=Path(__file__).resolve().parent
N='4x4x4_48_201'
def main(args):
    F=json.loads((D/(N+'_release5_hard_embedding.json')).read_text())
    A=tuple(tuple(v>>8 for v in x) for x in F['outer_factors'])
    assert [i for i,t in enumerate(A) if t[2]&4]==[2]
    base=A[2]
    @lru_cache(maxsize=None)
    def cases(Q,drop,k):
        old=[x for j,x in enumerate(A) if j not in drop]
        if not any(all(rank(list(Q[m])+[a[m] for j,a in zip(P,old) if j==m])==len(Q[m])+P.count(m) for m in range(3)) for P in product(range(3),repeat=len(old))):return None
        out=[]
        for U in product(S,repeat=3):
            if any(any(x not in U[m] for x in Q[m]) for m in range(3)):continue
            lim=9-k-len(drop)+sum(map(len,Q))-sum(map(bdim,U))-sum(any(a[m] not in U[m] for m in range(3)) for a in old)
            if lim>=0:out.append((U,lim))
        return out
    @lru_cache(maxsize=16384)
    def cut(t):
        return [rank_cut(S,t,m) for m in range(3)]
    @lru_cache(maxsize=400000)
    def exact(e,u,l):
        V,L=maps(u);y=xor_words(V[x] for x in e)
        return admits(y,L,l)
    @lru_cache(maxsize=40000)
    def cert(Q,drop,K,saved=None):
        U1=cases(Q,drop,len(K) if saved is None else saved)
        if U1 is None:return False
        add=tuple(sorted(A+K));R=cut(add)
        for U,lim in U1:
            if max(R[m][U[m]] for m in range(3))>lim:continue
            if exact(add,U,lim):return False
        return True
    tic=time.monotonic();result={}
    for m in range(2):
        a,b=base[m],base[1-m]
        mk=lambda x,y,w: (x,y,w) if m==0 else (y,x,w)
        force=lambda x,y: (tuple(x),tuple(y),()) if m==0 else (tuple(y),tuple(x),())
        fail=[];ct=Counter()
        if args.all:
            for z,y in product(range(8),repeat=2):
                k=z^y^b
                if tuple(sorted((z,y,k)))!=(z,y,k):continue
                for c,d,e in product(range(4,8),repeat=3):
                    K=tuple(sorted((mk(a,z,c),mk(a,y,d),mk(a,k,e))))
                    ok=cert(force((a,),()),(2,),K)
                    ct['all']+=1;ct['all_closed']+=ok
                    if not ok:fail.append(('all',m,K))
        if args.pair:
            for z,y,c,d,e in product(range(8),range(8),range(4,8),range(4,8),range(4,8)):
                if (y,c)>(y^b,d):continue
                K=tuple(sorted((mk(z,y,c),mk(z,y^b,d),mk(z^a,b,e))))
                pair=tuple(sorted((mk(z,y,c),mk(z,y^b,d))))
                ok=False
                # These follow from equality of the two A factors and B1+B2=B3=b_old.
                if z:
                    ok=cert(force((z,),()),(),pair)
                    if not ok:ok=cert(force((z,),(b,)),(2,),K)
                if not ok and y not in (0,b):
                    ok=cert(force((),tuple(sorted((y,b)))),(2,),K)
                    if not ok:ok=cert(force((),tuple(sorted((y^b,b)))),(2,),K)
                if not ok:
                    # Killing B3=b_old annihilates candidate 3 and the old anchor, while
                    # the two repeated-A candidates merge since their projected B agree.
                    ok=cert(force((),(b,)),(2,),K,saved=2)
                ct['pair']+=1;ct['pair_closed']+=ok
                if not ok:fail.append(('pair',m,K,z,y,c,d,e))
        print('mode',m,'counts',dict(ct),'seconds',round(time.monotonic()-tic,1),'cache',cert.cache_info(),flush=True)
        result[m]={'counts':ct,'not_excluded':fail}
    (D/(N+'_hard5_rank1_contraction3_matroid'+('_all' if args.all else '')+('_pair' if args.pair else '')+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--all',action='store_true');p.add_argument('--pair',action='store_true');main(p.parse_args())
