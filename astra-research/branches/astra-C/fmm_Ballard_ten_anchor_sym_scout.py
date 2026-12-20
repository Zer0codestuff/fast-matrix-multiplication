"""Pilot on missing anchor witnesses: saturated Veronese kernel congruence and one excess."""
from pathlib import Path
import sys
h=Path('fmm_Ballard_ten_anchor_drop_scout.py').read_text();i=h.index('def calc(T,x):');j=h.index('D=json.loads(Path(a.source)');tail=h[j:];exec(h[:i]);
from itertools import combinations

def calc(T,x):
 d,b,c=T.shape;X=np.einsum('i,ijk->jk',x,T)%p0;s=rank(X);N=null(X);P=null(X.T).T;Q=T@N%p0;W=P@T%p0;both=np.hstack((Q.reshape(d,-1),W.reshape(d,-1)));ind=rref(both.T)[1];m=len(ind);l=rank(Q.transpose(0,2,1).reshape(-1,b));r=rank(W.reshape(-1,c));Z={}
 if m==d-1:
  G=np.vstack((quadrics(Q[ind,:,:]),quadrics(W[ind,:,:])));V=null(G);k=V.shape[1];Z['qdim']=k;I,J=np.triu_indices(m);L=np.zeros((k,m,m),dtype=np.int64);L[:,I,J]=V.T;L[:,J,I]=V.T
  Z['common_kernel']=m-rank(L.reshape(-1,m))
  if k==m:
   for _ in range(10):
    zz=np.random.default_rng(_).integers(low=-3,high=4,size=k);S=np.einsum('i,ijk->jk',zz,L)%p0;N0=nmod_mat(S.tolist(),p0)
    if N0.rank()!=m:continue
    C0=np.asarray(N0.inv().tolist(),dtype=np.int64);LL=np.asarray([C0@xx%p0 for xx in L]);Z['commuting']=not any(np.any((xx@yy-yy@xx)%p0) for xx,yy in combinations(LL,2));break
   else:Z['singular']=True
  if k==m+1:
   Y=[]
   for i in range(-1,m):
    for j in range(i+1,m):
     for u in (-1,0,1):
      v=np.zeros(m,dtype=np.int64);v[j]=1
      if i>=0:v[i]=u
      if rank(L@v)<=2:Y.append(v)
   Z['meta_sparse_span']=rank(np.asarray(Y,dtype=np.int64)) if Y else 0
 return dict(rank=s,left=l,right=r,m=m,quadrics=Z)
exec(tail);
