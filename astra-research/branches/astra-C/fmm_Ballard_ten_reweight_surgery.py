"""Linear scout: reallocate fixed rank-one term weights while keeping a smaller CP repair support."""
from pathlib import Path
from itertools import product
import argparse,json,random,numpy as np
from flint import nmod_mat
from sympy import Matrix,lcm
from fmm_ballard_standard_cyclic_two_fixed import seed
p0=65521;rng=random.Random(552)
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',default='C-FMM-414-Ballard-ten-koszul-survivors.json');P.add_argument('--scouts',type=int,default=800);a=P.parse_args();J=json.loads(Path(a.source).read_text())['survivors'];
F,U=seed();term=np.concatenate([np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]])
def data(M):
 return nmod_mat((M%p0).tolist(),p0)
def null(M):
 V,r=data(M).nullspace();return np.asarray(V.tolist(),dtype=np.int64)[:,:r]
def rank(M):
 return data(M).rank() if all(M.shape) else 0

def system(ids,axes):
 Z=[j for j in range(len(term)) if j not in ids];P=[null(term[list(ids),j,:]).T for j in range(3)];W=[term[Z,j,:].T for j in range(3)];L=[]
 for m in axes:
  if not len(P[m]):continue
  A=P[m]@W[m]%p0;B,C=[W[(m+j)%3] for j in (1,2)];D=np.einsum('ir,jr,kr->ijkr',A,B,C).reshape(-1,len(Z));L.append(D%p0)
 G=np.vstack(L) if L else np.zeros((0,len(Z)),dtype=np.int64);I=np.flatnonzero(np.any(G,axis=0));return G,Z,I,[9-len(R) for R in P]

def exact(ids,axes,Z):
 P=[Matrix(term[list(ids),j,:].tolist()).nullspace() for j in range(3)];W=[Matrix(term[Z,j,:].T.tolist()) for j in range(3)];L=[]
 for m in axes:
  if not len(P[m]):continue
  A=Matrix.hstack(*P[m]).T*W[m];B,C=[W[(m+j)%3] for j in (1,2)];L.extend([[A[i,l]*B[j,l]*C[k,l] for l in range(len(Z))] for i,j,k in product(range(A.rows),range(B.rows),range(C.rows))]);
 if not L:return Matrix.eye(len(Z)),[]
 M=Matrix(L);I=[j for j in range(len(Z)) if any(M[:,j])];D=M[:,I].nullspace();E=[]
 for d in D:
  Q=[0]*len(Z)
  for i,s in zip(I,d):Q[i]=int(s*lcm(*(v.q for v in d)))
  E.append(Q)
 return E,I

out=[];counts={};cases=[(i,q['ids']) for i,q in enumerate(J)];seen={tuple(q) for _,q in cases}
for i in range(a.scouts):
 q=sorted(rng.sample(range(23),10))
 if tuple(q) not in seen:seen.add(tuple(q));cases.append((306+i,q))
for j,(i,ids) in enumerate(cases):
 for axes in [(0,1,2),(0,1),(0,2),(1,2)]:
  G,Z,I,d=system(ids,axes);N=len(I)-rank(G[:,I]);E=[]
  if N:
   E,K=exact(ids,axes,Z)
   if E:
    o=dict(case=i,ids=ids,kept=Z,axes=list(axes),d=d,dimension=len(E),kernel=E);out.append(o);print(o,flush=True)
  key=str(axes);v=counts.setdefault(key,[0,0,0,0]);v[0]+=1;v[1]+=bool(N);v[2]+=bool(E);v[3]+=len(Z)-len(I)
 if j%20==0 or j+1==len(cases):Path(a.out).write_text(json.dumps(dict(processed=j+1,statistics=counts,result=out),indent=2))
