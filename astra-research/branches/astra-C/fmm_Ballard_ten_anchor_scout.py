"""Pilot only: test exact-anchor necessary conditions on sparse rational rank-locus samples mod p."""
from pathlib import Path
from itertools import product,combinations
from math import comb
import argparse,json,random,numpy as np
from flint import nmod_mat
from fmm_ballard_standard_cyclic_two_fixed import seed
p0=65521;rng=random.Random(532)
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',default='C-FMM-414-Ballard-ten-koszul-survivors.json');P.add_argument('--only',required=True);P.add_argument('--modes',type=int,default=3);P.add_argument('--dense',type=int,default=5);a=P.parse_args();J=json.loads(Path(a.source).read_text())['survivors'];
F,U=seed();term=np.concatenate([np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]])
def rank(M):
 return nmod_mat((M%p0).tolist(),p0).rank() if all(M.shape) else 0
def rref(M):
 if not all(M.shape):return M,[]
 A,n=nmod_mat((M%p0).tolist(),p0).rref();X=np.asarray(A.tolist(),dtype=np.int64).reshape(M.shape)[:n];sel=[int(np.flatnonzero(row)[0]) for row in X];return X,sel
def null(M):
 X,L=rref(M);n=M.shape[1];I=[j for j in range(n) if j not in L];G=np.zeros((n,len(I)),dtype=np.int64);G[I,:]=np.eye(len(I),dtype=np.int64)
 if L:G[L,:]=-X[:,I]%p0
 return G
def quadrics(V):
 d,b,c=V.shape;I,J=np.triu_indices(d);q=list(product(combinations(range(b),2),combinations(range(c),2)));ij=np.asarray([(*i,*j) for i,j in q],dtype=int)
 if not len(ij):return np.zeros((0,len(I)),dtype=np.int64)
 i,j,k,l=ij.T;U,T,S,R=V[:,i,k].T,V[:,j,l].T,V[:,i,l].T,V[:,j,k].T;return (U[:,I]*T[:,J]-S[:,I]*R[:,J]+(U[:,J]*T[:,I]-S[:,J]*R[:,I])*(I!=J)[None,:])%p0

def anchor(T,x,k):
 d,b,c=T.shape;X=np.einsum('i,ijk->jk',x,T)%p0;s=rank(X)
 if s<k:return s,'low',None
 if s>k:return s,'high',None
 N=null(X);M=null(X.T).T
 V0=T@N%p0;W0=M@T%p0
 b0=rank(V0.transpose(0,2,1).reshape(-1,b));c0=rank(W0.reshape(-1,c));v0=rank(np.hstack((V0.reshape(d,-1),W0.reshape(d,-1))))
 if b0>d-1 or c0>d-1:return s,'side',[b0,c0,v0]
 if v0<d-1:return s,'drop',[b0,c0,v0]
 i=int(np.flatnonzero(x)[0]);V=np.delete(V0,i,axis=0);W=np.delete(W0,i,axis=0)
 G=np.vstack((quadrics(V),quadrics(W)));q=rank(G)
 return s,('quadrics' if q>comb(d,2)-(d-1) else 'pass'),[b0,c0,v0,q]

def sample(A):
 d,n=A.shape;k=10-d;O={}
 for Z in combinations(range(n),d-1):
  N=null(A[:,Z].T)
  if not N.shape[1]:continue
  H=list(N.T)
  if len(H)>1:
   H += [v+w for v,w in combinations(H,2)]
   H += [N@np.array([rng.randint(-2,2) for _ in range(N.shape[1])]) for _ in range(a.dense)]
  for x in H:
   x=x%p0;I=np.flatnonzero(x)
   if len(I): O[tuple(x*pow(int(x[I[0]]),-1,p0)%p0)]=len(Z)
 return O
out={}
for ix in a.only.split(','):
 q=J[int(ix)];ids=q['ids'];W=[term[ids,j,:].T for j in range(3)];R=[rref(V.T)[1] for V in W];W=[V[k,:] for V,k in zip(W,R)];L=[]
 for m in sorted(range(3),key=lambda j:-len(W[j]))[:a.modes]:
  A,B,C=[W[(m+j)%3] for j in range(3)];T=np.einsum('ir,jr,kr->ijk',A,B,C);d=len(A);k=10-d;v={};row=[]
  for x in sample(A):
   s,label,z=anchor(T,np.asarray(x,dtype=np.int64),k)
   v[label]=v.get(label,0)+1
   if label!='high':row.append(dict(x=list(map(int,x)),rank=s,label=label,profile=z))
  def r(M):return rank(np.asarray(M,dtype=np.int64)) if len(M) else 0
  stats=(d,k,v,r([z['x'] for z in row]),r([z['x'] for z in row if z['label'] in ('low','drop','pass')]))
  print(ix,m,stats,flush=True);L.append(dict(ids=ids,mode=m,coords=R,d=d,k=k,stats=stats,samples=row))
 out[ix]=L;Path(a.out).write_text(json.dumps(out,indent=2))
