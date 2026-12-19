"""Common row/column-kill pairs for rank-two slices in the E36 residual."""
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
from pathlib import Path
from flint import nmod_mat
import numpy as np,json
from E55_shared_commutator_images import core,P
from koszul_collision_packet_bounds import koszul
p=Path(__file__).resolve().parent
def n(A):
 if isinstance(A,np.ndarray):A=A.tolist()
 return nmod_mat(A,P)
def null(A):
 R,r=A.nullspace()
 return np.array(R.tolist(),dtype=np.int64)[:,:r]
def rref(A):
 B,r=n(A).rref();return np.array(B.tolist(),dtype=np.int64)[:r]
def project(T,a,b):
 A=null(n(np.array([a])));B=null(n(np.array([b])))
 U=np.einsum('ijk,jp->ipk',T,A)%P
 V=np.einsum('ipk,kq->ipq',U,B)%P
 return V,A,B
def concise(T):
 for i in range(3):
    K=np.moveaxis(T,i,0);d=K.shape
    L=rref(K.reshape((d[0],-1)).T)
    I=[next(i for i,v in enumerate(R)if v)for R in L]
    T=np.take(T,I,axis=i)
 return T
def run():
 J=json.load(open(p/'E61-E36-residual-slice-minima.json'));rng=Random(344801);T=np.array(core(),dtype=np.int64)
 U=J['low']['2'];V=[np.einsum('i,ijk->jk',a,T)%P for a in U];L=[null(n(u.T)).T for u in V];R=[null(n(u)).T for u in V];D=defaultdict(list);S=[]
 for i,j in combinations(range(len(U)),2):
    if n([U[i],U[j]]).rank()!=2:continue
    A=null(n(np.vstack((L[i],L[j]))));B=null(n(np.vstack((R[i],R[j]))))
    if not A.shape[1]or not B.shape[1]:continue
    def rays(V):
        if V.shape[1]==1:return [V[:,0]]
        return [V@u%P for u in product((-1,0,1),repeat=V.shape[1])if next((x for x in u if x),0)==1]
    for a,b in product(rays(A),rays(B)):
       X,QA,QB=project(T,a,b);Y=X.reshape(7,-1);q=n(Y).rank();count=7-q
       if count<2:continue
       H=concise(X);dm=H.shape
       S.append((i,j,dm,q));best=0
       for j0 in range(3):
          G=np.moveaxis(H,j0,0);a0,b0,c0=G.shape
          for m in (3,5,7):
             if m>a0:continue
             r=(m-1)//2;w=1 if r==0 else (2 if r==1 else 6 if r==2 else 20)
             for _ in range(3):
                U1=np.array([[rng.randrange(P)for z in range(a0)]for z in range(m)],dtype=np.int64)if m<a0 else np.eye(m,dtype=np.int64)
                F=(U1@G.reshape(a0,-1)%P).reshape(m,b0,c0)
                k=n(koszul(F,r)).rank();lb=(k+w-1)//w+count
                if lb>best:best=lb
                if lb>=12:
                   print('found modular candidate',i,j,'dims',dm,'drop',count,'total lower',lb,flush=True)
                   (p/'E62-E36-two-slice-substitution-candidate.json').write_text(json.dumps(dict(dirs=[U[i],U[j]],row=a.tolist(),col=b.tolist(),dims=dm,axis=j0,projection=U1.tolist(),lower=lb),indent=2)+'\n');return
       D[best].append(dm)
 print('accepted',len(S),'best classes',dict(Counter({k:len(v)for k,v in D.items()})),flush=True)
if __name__=='__main__':run()
