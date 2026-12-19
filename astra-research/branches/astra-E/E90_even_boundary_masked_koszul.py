"""Partial Koszul rows/cols with every arbitrary substitution correction removed."""
import json,sys,time
from itertools import product,combinations,permutations
from pathlib import Path
from flint import nmod_mat
from sympy import Matrix
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow,breadth_first_order
from E68_even_full_boundary_packets import read,reduce
from koszul_collision_packet_bounds import koszul,P
from math import comb
p=Path(__file__).parent
def run(N,j,lim):
    T,_r,V=reduce(read(N)['boundary',j]);n=len(V)
    T=[tuple(Matrix(q)for q in X)for X in T]
    special=Matrix.hstack(*(T[i][0]for i in range(0,12,3)))
    H=Matrix.hstack(*(v for i in range(0,12,3)for v in T[i][1:]),*(v for X in T[12:] for v in X))
    G=Matrix.hstack(*H.columnspace())
    assert G.cols==n-4 and Matrix.hstack(G,special).det()
    make=Matrix.hstack(G,special).inv()[:n-4,:]
    U=[[make*V for V in X] for X in T]
    assert Matrix([[u*v for u in U[i][1] for v in U[i][2]] for i in range(0,12,3)]).rank()==4
    for i in range(0,12,3):
        assert U[i][0]==Matrix.zeros(n-4,1)
        assert all(Matrix.hstack(a,b).rank()==1 for k in (1,2)
                   for a,b in zip(T[i+k],T[i][k:]+T[i][:k],strict=True))
    def mod(x):return int(x.p)*pow(int(x.q),-1,P)%P
    S=np.array([[[mod(g)for g in v]for v in w]for w in U],dtype=np.int64)
    exactmask=np.array([[[bool(g)for g in v]for v in w]for w in U],dtype=bool)
    assert np.array_equal(exactmask[:12].any(axis=2).sum(axis=1),[2]*12)
    bases=[list(range(11)),list(range(7))]
    rg=np.random.default_rng(99847);orders=list(combinations(range(11),7))+list(combinations(range(11),9))
    bases+=list(map(list,[orders[i]for i in rg.permutation(len(orders))[:lim]]))
    tm=time.perf_counter();best=11;ans=[]
    for f,X in enumerate(bases):
        a,b,c=len(X),11,11
        C=S.copy()[:,[0,1,2],:]
        Q=[C[:,0,X],C[:,1,:],C[:,2,:]]
        # Nuisance zero pattern for arbitrary vectors (with the other factors fixed).
        H=np.zeros((a,b,c),dtype=np.int64);Z=H.copy()
        for i in range(26):
            V=[v[i] for v in Q]
            if i<12:
                V=[exactmask[i,0,X],exactmask[i,1,:],exactmask[i,2,:]]
                V=[u if np.any(exactmask[i,k]) else np.ones(len(u),dtype=bool)for k,u in enumerate(V)]
                H |= np.multiply.outer(np.multiply.outer(V[0],V[1]),V[2])
            else: Z=(Z+np.multiply.outer(np.multiply.outer(V[0],V[1])%P,V[2])%P)%P
        for e in range(1,min(4,a-1)):
            k0=comb(a-1,e)
            K=koszul(Z,e)
            Mask=koszul(H,e)!=0
            nr,nc=K.shape
            if min(nr,nc)<=best*k0:continue
            u,v=np.where(Mask)
            ii=np.concatenate(([nr+nc]*nr,u,np.arange(nr,nr+nc)))
            jj=np.concatenate((np.arange(nr),v+nr,[nr+nc+1]*nc))
            for w in ((1,1),(3,2),(2,3),(1,4),(4,1),(1,6),(6,1)):
                ww=np.concatenate(([w[0]]*nr,np.repeat(10**6,len(u)),[w[1]]*nc)).astype(np.int32)
                A=csr_matrix((ww,(ii,jj)),shape=(nr+nc+2,nr+nc+2))
                F=maximum_flow(A,nr+nc,nr+nc+1)
                D0=A-F.flow;D0.eliminate_zeros()
                L=breadth_first_order(D0,nr+nc,return_predecessors=False);l=set(L.tolist())
                r=[i for i in range(nr)if i in l];s=[x for x in range(nc)if x+nr not in l]
                if min(len(r),len(s))<=best*k0:continue
                assert not Mask[np.ix_(r,s)].any()
                E0=K[np.ix_(r,s)]
                q=nmod_mat(E0.tolist(),P).rank();bound=(q+k0-1)//k0
                if bound>best:
                    best=bound;R=dict(a=X,k=e,w=w,rows=r,cols=s,nr=nr,nc=nc,rank=q,den=k0,total=12+bound)
                    ans.append(R);print({m:v for m,v in R.items() if m not in ('rows','cols')},flush=True)
                    (p/f'E90-EVEN-BOUNDARY-MASKED-KOSZUL-n{N}-i{j}.json').write_text(json.dumps(ans,indent=2)+'\n')
        if f%15==0:print(f,'best',best,'sec',time.perf_counter()-tm,flush=True)
    (p/f'E90-EVEN-BOUNDARY-MASKED-KOSZUL-n{N}-i{j}.json').write_text(json.dumps(ans,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
