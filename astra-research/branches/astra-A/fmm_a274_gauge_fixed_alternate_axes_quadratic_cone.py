"""Remove slot scalings from exact fixed-axis tangent; compute all polarized quadratic forms and exact lines."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from flint import nmod_mat
import numpy as np
import argparse,json,math,time


def reduce_int(z):
 return z//math.gcd(*(int(x) for x in z))

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('tangents',nargs='+',type=Path);a=p.parse_args();T=json.loads(a.seed.read_bytes());P=[];start=time.monotonic()
 for f in a.tangents:
    X=json.loads(f.read_bytes());ax=X.get('axis_order','uvw');A,B,C=[np.array(T[k][275:],dtype=np.int64) for k in ax];r,du=A.shape;dv=B.shape[1];dc=C.shape[1];
    p0=[int(np.flatnonzero(row)[0]) for row in A];G=[]
    for N in X['local_fixed_W_orbit_support_generators']:
       z=np.zeros(r*(du+dv),dtype=np.int64)
       for i,x in N:z[i]=x
       D=z[:r*du].reshape(r,du);E=z[r*du:].reshape(r,dv);H=D[np.arange(r),p0]*A[np.arange(r),p0];D-=H[:,None]*A;E+=H[:,None]*B
       if np.any(z):G.append(reduce_int(z))
    Q=np.array(G,dtype=np.int64);_,rank=nmod_mat(Q.tolist(),65521).transpose().rref();N0=nmod_mat(Q.tolist(),65521).transpose().rref()[0];J=[next(j for j in range(len(G)) if N0[i,j]) for i in range(rank)];L=Q[J]
    # The r eliminated gauge directions are linearly independent; complementary rank certifies exact completeness.
    assert rank==X['nullity_exact']-r
    D=L[:,:r*du].reshape(-1,r,du);E=L[:,r*du:].reshape(-1,r,dv)
    Q0=[tuple(int(i) for i in np.flatnonzero(np.any(q!=0,axis=0))) for q in (D,E)]
    qp=[(i,j) for i in range(rank) for j in range(i,rank)];K=[];M0=[];uu=list(range(du));vv=list(range(dv));ww=list(range(dc));
    for i,j in qp:
       u=np.einsum('ri,rj,rk->ijk',D[i],E[j],C,optimize=True)
       if i!=j:u+=np.einsum('ri,rj,rk->ijk',D[j],E[i],C,optimize=True)
       K.append(u.ravel());M0.append(int(np.count_nonzero(u)))
    K=np.array(K,dtype=np.int64).T;I=np.flatnonzero(np.any(K,axis=1));M=K[I];rr=nmod_mat(M.tolist(),65521).transpose().rref()[0];rk=rr.rank();Ir=[next(j for j in range(len(I)) if rr[i,j]) for i in range(rk)]
    V=[];seen=set();count=[]
    def add(params):
       v=reduce_int(params@L);l=tuple(int(n) for n in v);z=next(x for x in l if x);z=tuple(-t for t in l) if z<0 else l
       if z in seen:return
       seen.add(z);V.append(dict(params=list(map(int,params)),delta=[[i,t] for i,t in enumerate(z) if t],changed_slots=int(np.count_nonzero(np.any(v[:r*du].reshape(r,du)!=0,axis=1)|np.any(v[r*du:].reshape(r,dv)!=0,axis=1)))))
    for i in range(rank):
       x=np.zeros(rank,dtype=np.int64);x[i]=1;basis=[int(j==i and k==i) for j,k in qp]
       if not np.any(M@basis):add(x)
    count.append(len(V))
    for k in (2,3):
     for ix in combinations(range(rank),k):
      for s in __import__('itertools').product((-1,1),repeat=k-1):
        x=np.zeros(rank,dtype=np.int64);x[list(ix)]=[1,*s];basis=np.array([x[i]*x[j] for i,j in qp],dtype=np.int64);h=np.flatnonzero(basis);v=M[:,h]@basis[h]
        if not np.any(v):add(x)
     count.append(len(V))
    R=dict(source=str(a.seed),tangent=str(f),axis_order=ax,raw_dims=[du,dv,dc],gauge_pivots=p0,slots=r,projective_tangent_dim=rank,gauge_fixed_integer_basis=[[[i,int(x)] for i,x in enumerate(q) if x] for q in L],quadratic_terms=qp,quadratic_nonzero_counts=M0,quadratic_support_rows=list(map(int,I)),quadratic_necessary_equations=[dict(tensor_row=int(I[k]),polynomial=[[i,int(c)] for i,c in enumerate(M[k]) if c]) for k in Ir],quadratic_equation_rank_lower=rk,exact_line_counts_up_to_generators=count,lines=V)
    P.append(R);print(dict(axis=ax,dim=rank,quad_rank_at_least=rk,quad_support=len(I),lines=count,elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),cases=P,scope='Complete projective first-order slice after quotienting 38 slot scalings. Deterministic exact line enumeration for ≤3 primitive gauge-fixed basis generators, coefficients ±1. The listed necessary quadratic equations are independent mod65521, but no assertion that they span all equations unless their exact rank is separately checked.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
