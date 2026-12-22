"""Finite bridge + native-side subsum recompression, exact over Q and C."""
from collections import Counter
import itertools as it,json
from pathlib import Path
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1238_portal_parallel_exact_rebase import dependencies
import sympy as sp

def independent_check(Z,r):
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        X=sorted({p[h]for p in Z});Y=sorted({(p[a],p[b])for p in Z})
        K=sp.Matrix([[Z.get(tuple([p if j==h else q if j==a else c for j in range(3)]),0)for q,c in Y]for p in X])
        if K.rank()>=r:return True
    return False

def run(k):
    _,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
    G=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text())['packets']
    assert len(G[-1])==1
    J=G[-1][0];A=set(it.chain.from_iterable(G[:7]));B=set(it.chain.from_iterable(G[7:14]));assert len(A)==len(B)==10
    C=Counter();L=[];other=[];levels={}
    base=[tensor([v])for v in T]
    for ii in it.combinations(sorted(A|B),k):
        n=k+1
        g=sum(i in A for i in ii)
        ids=(*ii,J)
        # Exact rational pair-span ranks. Paired independence means tensor flattening
        # along complementary mode has the full factor span of the selected terms.
        ss=[T[i]for i in ids];delta=tuple(sorted(len(dependencies([f[h]for f in ss])[0])for h in range(3)))
        C['total',g]+=1
        if max(delta)==n:
            X=tensor(ss)
            for h in range(3):
                V={}
                for z,w in X.items():V.setdefault((z[(h+1)%3],z[(h+2)%3]),{})[z[h]]=w
                if len(dependencies(V.values())[0])==n:
                    if (C['flat',g] & 127)==0:assert independent_check(X,n)
                    C['flat',g]+=1;break
            else:
                h=None
            if h is not None:continue
        X,d=compact(tensor(ss));D=tuple(sorted(d))
        levels[g,D]=levels.get((g,D),0)+1
        if max(d)>=n:
            C['flat',g]+=1;continue
        lbs=[]
        for h in range(3):
            for m in range(1,d[h]-1):
                r,z=koszul(X,d,h,m);lbs.append((r,h,m,z))
        best=max(lbs,default=(0,None,None,None))
        if best[0]>=n:
            C['koszul',g]+=1;continue
        b,cert=commutator(X,d,n)
        if b>=n:
            C['comm',g]+=1;continue
        L.append(dict(ids=ids,side_a=g,dims=d,flat=max(d),koszul=best,comm=b,cert=cert))
    return dict(counts={f'{a}/{v}':z for (a,v),z in sorted(C.items())},dimensions={f'{a}/{b}':v for (a,b),v in sorted(levels.items())},survivors=L)

if __name__=='__main__':
    import sys
    k=int(sys.argv[1]);R=run(k)
    with Path(f'FMM-A1516-native-bridge-subsums-{k+1}-result.json').open('x')as file:json.dump(R,file,indent=2)
    print(R['counts'],'survivors',len(R['survivors']))
