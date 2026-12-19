"""Different projections for each mode, killing all twelve special corrections."""
from functools import lru_cache as memo
from itertools import product,permutations
from pathlib import Path
import json,sys,time
from sympy import Matrix
from flint import nmod_mat
import numpy as np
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
    E=[U[i][j]for i in range(0,12,3)for j in (1,2)]
    def mod(x):return int(x.p)*pow(int(x.q),-1,P)%P
    @memo(None)
    def proj(mask):
       W=Matrix.hstack(*(E[k]for k in range(8)if mask&(1<<k)))if mask else Matrix.zeros(11,0)
       D=Matrix.hstack(*W.T.nullspace()).T
       assert D*W==Matrix.zeros(D.rows,W.cols)
       return D,np.array([[mod(x)for x in r]for r in D.tolist()],dtype=np.int64)
    def makeV(v):
       J=[(k,w)for k,w in enumerate(v)if not any(w)]
       assert len(J)==1
       j=J[0][0];X=[]
       for l in range(3):
          if l==j:continue
          k=next(k for k,w in enumerate(E)if Matrix.hstack(w,v[l]).rank()==1);X.append((l,k))
       return X
    F0=[makeV(w)for w in U[:12]]
    opts=set()
    for b in product((0,1),repeat=12):
       M=[0,0,0]
       for v,xy in zip(b,F0,strict=True):
          r,k=xy[v];M[r]|=1<<k
       M=min((tuple(M[i:i+3]+M[:i]) for i in range(3)))
       opts.add(M)
    opts=sorted(opts)
    print('opts',len(opts),flush=True)
    t0=time.perf_counter();best=11;ans=[];cnt=0
    S=np.array([[[mod(g)for g in v]for v in w]for w in U[12:]],dtype=np.int64)
    rng=np.random.default_rng(90755)
    for it,h in enumerate(rng.permutation(len(opts))):
       if it>=lim:break
       mask=opts[h]
       D=[proj(m)[1]for m in mask];a,b,c=[len(q)for q in D]
       W=[S[:,j,:]@D[j].T%P for j in range(3)];Z=np.zeros((a,b,c),dtype=np.int64)
       for U0,V0,X0 in zip(*W,strict=True):Z=(Z+np.multiply.outer(np.multiply.outer(U0,V0)%P,X0)%P)%P
       for l0,l1,l2 in ((0,1,2),(1,2,0),(2,0,1)):
          X=Z.transpose(l0,l1,l2);a0,b0,c0=X.shape
          for aa in range(a0,max(2,a0-2),-1):
             for e in range(1,min(aa-1,5)):
                k0=comb(aa-1,e);n0=comb(aa,e)*b0;n1=comb(aa,e+1)*c0
                if min(n0,n1)<=best*k0 or max(n0,n1)>2600:continue
                Y=X
                if aa!=a0:
                    L=rng.integers(0,P,(aa,a0),dtype=np.int64);Y=(L@X.reshape(a0,-1)%P).reshape(aa,b0,c0)
                V=koszul(Y,e);z=nmod_mat(V.tolist(),P).rank();cnt+=1
                bound=(z+k0-1)//k0
                if bound>best:
                    best=bound;J0=dict(mask=mask,dim=(a,b,c),perm=(l0,l1,l2),aa=aa,e=e,rank=z,den=k0,total=12+bound,extra=L.tolist()if aa!=a0 else None)
                    ans.append(J0);print(J0,flush=True)
                    (p/f'E91-EVEN-BOUNDARY-ASYM-n{N}-i{j}.json').write_text(json.dumps(ans,indent=2)+'\n')
       if it%100==0:print(it,'rank probes',cnt,'best',best,'sec',time.perf_counter()-t0,flush=True)
    (p/f'E91-EVEN-BOUNDARY-ASYM-n{N}-i{j}.json').write_text(json.dumps(ans,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
