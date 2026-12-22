"""Finite exact lower-certificate pilot: Strassen commutators on 10-cube completion."""
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,json,random
import sympy as sp
from fmm_a1521_masked_rank14_completion_search import setup
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense,ratpol_comb

def one(C,trials,seed):
    rr=random.Random(seed);d=10;best=0;cert=None
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        M=[[[0]*d for _ in range(d)]for _ in range(d)]
        for t,v in C.items():M[t[h]][t[a]][t[b]]=v%P
        def yy(w):return [[sum(z*a[i][j]for z,a in zip(w,M))%P for j in range(d)]for i in range(d)]
        for i in range(trials):
            w=[rr.randrange(-2,3)for _ in range(d)];U=mat_inv(yy(w))
            if U is None:continue
            u=[rr.randrange(-2,3)for _ in range(d)];v=[rr.randrange(-2,3)for _ in range(d)]
            V,W=mm(yy(u),U),mm(yy(v),U);F,G=mm(V,W),mm(W,V)
            r=rank_dense([[(f-g)%P for f,g in zip(e,x)]for e,x in zip(F,G)])
            if r>best:best=r;cert=[h,w,u,v]
            if best==10:return best,cert
    return best,cert

def main():
    _,T,_=setup();C={i:int(T[i])for i in it.product(range(10),repeat=3)if T[i]};assert all(T[i]==z for i,z in C.items())
    trials=28;R=[];rand=random.Random(222509)
    for count in (0,1,2,3):
        for j in range((1 if count==0 else 8)):
            F=C.copy()
            for h in range(count):
                for i in range(10):
                    t=tuple((i if g==h else 9 if g==(h+1)%3 else 8)for g in range(3))
                    F[t]=F.get(t,0)+rand.randrange(-2,3)
            r,c=one(F,trials,101273+j)
            print(count,j,r,flush=True)
            R.append(dict(free_axes=count,seed=j,rank=r,example=c))
    with Path('FMM-A1522-completion-full-commutator-pilot-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
