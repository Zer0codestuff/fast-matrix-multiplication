#!/usr/bin/env python3
"""Double light contraction: analyse two overlapping candidate terms in hard-five."""
from pathlib import Path
from itertools import product,combinations_with_replacement,combinations
from collections import Counter
from functools import lru_cache
import argparse,json,time
from residual_release5_rank1_short_abstract import PT,cube_bounds
from residual_release5_rank1_multi_conditional import bdim,maps,admits,S
from residual_structure import rank,xor_words
D=Path(__file__).resolve().parent
N='4x4x4_48_201'
def main(w):
    H=json.loads((D/(N+'_release5_hard_embedding.json')).read_text());A=tuple(tuple(v>>8 for v in x) for x in H['outer_factors'])
    qa,qb=2,1
    assert [i for i,t in enumerate(A) if (t[0]&qa).bit_count()%2]==[1]
    assert [i for i,t in enumerate(A) if (t[1]&qb).bit_count()%2]==[0]
    def active(x,y):return bool((x&qa).bit_count()%2 and (y&qb).bit_count()%2)
    L=[(a,b) for a,b in product(range(8),repeat=2) if active(a,b)]
    universe=tuple(t for t in product(range(8),repeat=3) if not active(*t[:2]))
    total=xor_words(PT[t] for t in A)
    @lru_cache(maxsize=None)
    def sub(U):
        V,_=maps(U)
        return V,tuple(set(V[t] for t in universe))
    H0=[];tic=time.monotonic()
    if w==2:sets=[(c,c) for c in range(1,8)]
    elif w==3:sets=[u[1:] for u in S if bdim(u)==2]
    else:sets=[u for u in combinations(range(1,8),4) if not xor_words(u) and rank(u)==3]
    for E in sets:
        f=system_labels(E)
        if not any(all(rank((f if m==2 else [])+[x[m] for j,x in zip(P,A) if j==m])-(len(f) if m==2 else 0)==P.count(m) for m in range(3)) for P in product(range(3),repeat=5)):
            print('old dependence for C labels',E);continue
        C=[]
        for U in product(S,S,tuple(u for u in S if all(c in u for c in E))):
            e=sum(any(a[m] not in U[m] for m in range(3)) for a in A);l=8-sum(map(bdim,U))-e
            if l>=0:C.append((U,l))
        fail=[];cache={};processed=0
        P=combinations_with_replacement(L,2) if w==2 else product(L,repeat=w)
        for R0 in P:
            T=tuple((a,b,c) for (a,b),c in zip(R0,E));K=total^xor_words(PT[t] for t in T);processed+=1
            if K not in cache:
                O=cube_bounds(K);R=[]
                for U,l in C:
                    if max(O[m][U[m]] for m in range(3))>l:continue
                    V,W=sub(U);z=xor_words(V[t] for t in A+T)
                    if admits(z,W,l):R.append((U,l))
                cache[K]=R
            if cache[K]:fail.append([T,cache[K]])
        print('outer C',E,'total',processed,'left',len(fail),'seconds',round(time.monotonic()-tic,2),flush=True)
        H0.append({'c':E[0] if w==2 else E,'checked':processed,'not_excluded':fail})
    (D/(N+f'_hard5_double_light_overlap{w}.json')).write_text(json.dumps(H0,separators=(',',':'))+'\n')
def system_labels(E):
    B=[]
    for x in E:
        if rank(B+[x])>len(B):B.append(x)
    return B
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--size',type=int,choices=(2,3,4),default=2);main(p.parse_args().size)
