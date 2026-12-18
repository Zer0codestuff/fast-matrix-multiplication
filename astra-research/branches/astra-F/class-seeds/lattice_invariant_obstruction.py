#!/usr/bin/env python3
"""A nonintegral contraction rules out integralizing these rational terms by any common isotopy."""
from fractions import Fraction
from itertools import product,combinations_with_replacement
from pathlib import Path
import gzip,json,sys
D=Path(sys.argv[1])
Q=[]
with gzip.open(D,'rt') as f:
    assert f.readline().strip()=='FMMQ1 4 4 4 50'
    for l in f:
        x=iter(map(int,l.split()));s=Fraction(next(x),next(x));R=[]
        for i in range(3):
            M=[0]*16
            for _ in range(next(x)):j=next(x);M[j]=next(x)
            R.append(M)
        assert not list(x)
        Q.append((s,R))
assert len(Q)==50
def prodmod(A,B,p):
    return [sum(A[4*i+k]*B[4*k+j] for k in range(4))%p for i in range(4) for j in range(4)]
def identity():
    return [int(i==j) for i in range(4) for j in range(4)]
def contract(ids,pi,wts,mod):
    K=len(ids);seen=set();cycles=[];numerator=1
    for m in range(3):
        for i in range(K):
            if (m,i) in seen:continue
            u,v=m,i;Y=identity();cyc=[]
            while (u,v) not in seen:
                seen.add((u,v))
                Y=prodmod(Y,Q[ids[v]][1][u],mod)
                cyc.append((u,ids[v]))
                u,v=(u+1)%3,pi[u][v]
            assert (u,v)==(m,i)
            n=sum(Y[5*j] for j in range(4))%mod
            numerator=numerator*n%mod;cycles.append({'mode_and_term':cyc,'trace_mod_d':n})
    r=(numerator*wts.numerator)%mod
    if r:return {'degree':K,'term_ids':ids,'numerator_mod_d':r,'denominator':mod,'cycles':cycles,'proof':'integral term tensors give every complete cyclic integral contraction; common isotopy cancels on each internal matrix index'}
def search():
    for K in (1,2,3):
        from itertools import permutations
        perms=list(permutations(range(K)))
        ct=0
        for ids in combinations_with_replacement(range(len(Q)),K):
            w=Fraction(1)
            for i in ids:w*=Q[i][0]
            m=w.denominator
            if m==1:continue
            for x in product(perms,repeat=3):
                ct+=1
                out=contract(ids,x,w,m)
                if out:
                    out['checks_before_and_including_witness']=ct
                    return out
        print(K,'degree contractions tested',ct,flush=True)
    return {'found':False,'max_degree':3}
out=search();print(out,flush=True)
(D.parent/'isotopy_integrality_obstruction.json').write_text(json.dumps(out,indent=2)+'\n')
