#!/usr/bin/env python3
"""Exact finite screen: split, then a flip through the split mode at a native direction."""
from pathlib import Path
from functools import lru_cache
from random import Random
from itertools import product,combinations
import sys,json,time
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent.parent))
from lift_core import *
shape=(16,16,16);goal=matmul_target((4,4,4))
def read(n):
    if n=='AT47':return canonical_library(H.parent.parent/'alphatensor_factorizations_f2.npz')[1]
    if n=='KM47':return canonical_library(H.parent.parent/'km47/km47_seed.npz')[1]
    return json.loads((H.parent/n/'native_masks.json').read_text())['terms']
def system_cols(L):
    P={}
    for x in L:
        while x:
            i=x.bit_length()-1
            if i not in P:P[i]=x;break
            x^=P[i]
    return P
def member(P,x):
    while x:
        i=x.bit_length()-1
        if i not in P:return False
        x^=P[i]
    return True
def flip(S,j,k,f,p):
    q=3-f-p
    A=list(S[j]);B=list(S[k]);assert A[f]==B[f]
    A[p]^=B[p];B[q]^=A[q]
    R=list(S);R[j]=A;R[k]=B
    return R
def main(n):
    S=read(n);assert all(len({x[m] for x in S})==47 for m in range(3));R=residual(S,shape,goal);Q=BinaryQuotient.build(jacobian(S,shape),4096,R);d=len(Q.free)
    rng=Random(47100848);D0=[rng.getrandbits(d) for _ in range(160)]
    proj=lambda x:sum(((x&y).bit_count()%2)<<j for j,y in enumerate(D0))
    M=[proj(x) for x in Q.q];rhs=proj(Q.target)
    assert rhs and rhs==xor_words(M[i] for i in bits(R))
    @lru_cache(maxsize=None)
    def line(mode,a,b):
        ind=[i for i in range(3) if i!=mode];L=[]
        for i in range(16):
            p=[0]*3;p[mode]=1<<i;p[ind[0]]=a;p[ind[1]]=b
            L.append(xor_words(M[k] for k in bits(rank1(*p,shape))))
        return tuple(L)
    def get(mode,T):return line(mode,*(T[m] for m in range(3) if m!=mode))
    candidates=[];ct=[0]*3;exact=[];t0=time.monotonic()
    for j,k,f in product(range(47),range(47),range(3)):
        if j==k:continue
        d=S[k][f]
        if d==S[j][f]:continue # otherwise the "split" has a zero summand
        A=list(S[j]);B=list(S[j]);A[f]=d;B[f]^=d;G=list(S)+[B];G[j]=A
        for p in (i for i in range(3) if i!=f):
            q=3-f-p
            C=list(A);C[p]=S[k][p]
            F=flip(G,j,k,f,p)
            assert xor_words(rank1(*x,shape) for x in F)==goal
            if any(not all(x) for x in F):continue
            assert len({tuple(x) for x in F})==48 # a cancelling pair would give rank <=46
            L=get(p,A)+get(q,A)+get(f,C);P=system_cols(L);ct[f]+=1
            if ct[f] in (1,43,1176):
                re=residual(F,shape,goal);J=list(jacobian(F,shape))
                assert member(P,xor_words(M[i] for i in bits(re^R)))
                assert all(member(P,xor_words(M[i] for i in bits(x))) for x in J)
            if not member(P,rhs):continue
            candidates.append((j,k,f,p))
            J=list(jacobian(F,shape));rhs0=residual(F,shape,goal)
            if member(system_cols(J),rhs0):exact.append({'split_flip':(j,k,f,p),'terms_mod2':F})
    out={'tested_axis':ct,'compatible_compressed':candidates,'compatible_exact_mod4_shape':exact,'seconds':time.monotonic()-t0}
    p=H/f'{n}_split_flip_through_split_axis.json';p.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(n,ct,'candidates',len(candidates),'full mod4',len(exact),'seconds',round(out['seconds'],1),flush=True)
if __name__=='__main__':main(sys.argv[1])
