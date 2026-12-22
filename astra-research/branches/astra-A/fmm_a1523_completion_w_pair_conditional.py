"""Empirical localization of the exact 9-minor obstruction after erasing L on the contraction axis."""
import itertools as it,json,random
from pathlib import Path
from fmm_a1521_masked_rank14_completion_search import setup
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense

def one(C,seed,tries=48):
    rr=random.Random(seed);d=10;best=0;cert=None;h=0;a,b=1,2
    M=[[[0]*d for _ in range(d)]for _ in range(d)]
    for t,v in C.items():M[t[h]][t[a]][t[b]]=v%P
    def yy(w):return [[sum(z*a[i][j]for z,a in zip(w,M))%P for j in range(d)]for i in range(d)]
    for i in range(tries):
        w=[rr.randrange(-2,3)for _ in range(d)];w[8]=0;w[9]=1;U=mat_inv(yy(w))
        if U is None:continue
        u=[rr.randrange(-2,3)for _ in range(d)];v=[rr.randrange(-2,3)for _ in range(d)]
        u[8]=v[8]=0
        V,W=mm(yy(u),U),mm(yy(v),U);F,G=mm(V,W),mm(W,V)
        r=rank_dense([[(f-g)%P for f,g in zip(e,x)]for e,x in zip(F,G)])
        if r>best:best=r;cert=[h,w,u,v]
        if best==10:return best,cert
    return best,cert

def main():
    _,T,_=setup();C={i:int(T[i])for i in it.product(range(10),repeat=3)if T[i]};assert all(T[i]==z for i,z in C.items())
    R=[]
    for i,j in it.product(range(10),repeat=2):
        Q=C.copy();Q[i,9,8]=1;Q[8,j,9]=87;Q[9,8,j]=1
        r,c=one(Q,444+i+10*j,24);R.append([i,j,r,c]);print(i,j,r,flush=True)
    with Path('FMM-A1523-completion-erasing-pair-obstruction-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
