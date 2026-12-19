"""Sparse power-of-linear exclusion for low-rank slice loci via exact Cauchy–Binet coefficients."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from math import factorial,prod
import argparse,json,collections,numpy as np
from flint import nmod_mat,fmpz_mat,fmpq_mat
from fmm_ballard_standard_cyclic_two_fixed import seed
p=65521
P=argparse.ArgumentParser();P.add_argument('--source',required=True);P.add_argument('--skip',required=True);P.add_argument('--out',required=True);P.add_argument('--support',type=int,default=5);a=P.parse_args();J=json.loads(Path(a.source).read_text())['survivors'];excluded={tuple(q) for q in json.loads(Path(a.skip).read_text())}
F,U=seed();terms=np.concatenate([np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]])
def pp(M):
 return [next(i for i in range(M.ncols()) if M[j,i]) for j in range(M.nrows()) if any(M[j,i] for i in range(M.ncols()))]

def coeff(A,S,no):
    n=A.shape[0];d={(0,)*n:1}
    for t in S:
       E=collections.defaultdict(int)
       for J,w in d.items():
          for i,v in enumerate(A[:,t]):
             if v:E[J[:i]+(J[i]+1,)+J[i+1:]]+=w*int(v)
       d=E
    return [d.get(m,0) for m in no]

def minors(A,k,S0):
 I=list(combinations(range(A.shape[0]),k));T=[]
 for r in I:
    M=[]
    for s in S0:
       M.append(int(fmpz_mat([[int(A[i,j]) for j in s] for i in r]).det()))
    T.append(M)
 return I,np.asarray(T,dtype=np.int64)

def matarray(M):return np.asarray([[int(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())],dtype=np.int64)
O={}
for ix,r in enumerate(J):
 ids=r['ids'];goal=r['goal'];
 if tuple(ids) in excluded:continue
 W=[terms[ids,j,:].T for j in range(3)];sel=[pp(nmod_mat(V.T.tolist(),p).rref()[0]) for V in W];W=[V[k,:] for k,V in zip(sel,W)];L=[];done=False
 for m in sorted(range(3),key=lambda j:-W[j].shape[0]):
  A,B,C=[W[(j+m)%3] for j in range(3)];n,b,c=A.shape[0],B.shape[0],C.shape[0];k=goal-n+2
  if k>min(b,c) or k<2:continue
  S=list(combinations(range(len(ids)),k));I,B0=minors(B,k,S);J2,C0=minors(C,k,S)
  mon=list(combinations_with_replacement(range(n),k));no=[tuple(q.count(i) for i in range(n)) for q in mon]
  P0=np.asarray([coeff(A,s,no) for s in S],dtype=np.int64);G=((B0[:,None,:]*C0[None,:,:]).reshape(-1,len(S)))@P0;nmon=len(no)
  H,rank=nmod_mat((G%p).tolist(),p).rref();H=matarray(H)[:rank];I0=[int(np.flatnonzero(z)[0]) for z in H];free=sorted(set(range(nmon))-set(I0));
  for sz in range(1,min(n,a.support)+1):
   V=[]
   for vv in combinations(range(n),sz):
    for sg in product((1,-1),repeat=sz-1):
     q=[0]*n
     for j,s in zip(vv,(1,*sg)):q[j]=s
     V.append(q)
   Z=np.array(V,dtype=np.int64);G0=np.prod(Z[:,np.asarray(mon)],axis=2)*np.asarray([factorial(k)//prod(factorial(s) for s in v) for v in no]);L0=G0[:,free]-G0[:,I0]@H[:,free]%p
   hits=np.flatnonzero(np.all(L0%p==0,axis=1));
   if len(hits):
    rr=pp(nmod_mat(G.T.tolist(),p).rref()[0]);M=fmpz_mat([[int(G[i,j]) for i in rr] for j in I0]);E=fmpz_mat([[int(G[i,j]) for i in rr] for j in range(nmon)]);
    for h in hits:
       V0=fmpz_mat([[int(G0[h,j])] for j in I0]);y=M.solve(V0);q=E*y
       if all(q[j,0]==int(G0[h,j]) for j in range(nmon)):
          L.append(dict(case=ix,ids=ids,mode=m,coordinates=sel,power=k,linear=Z[h].tolist(),terms=[dict(minor=[I[j//len(J2)],J2[j%len(J2)]],coefficient=str(y[i,0])) for i,j in enumerate(rr) if y[i,0]]));done=True;break
    if done:break
  print(ix,m,k,G.shape,rank,'hit',done,flush=True)
  if done:break
 if L:O[ix]=L;Path(a.out).write_text(json.dumps(O,indent=2))
Path(a.out).write_text(json.dumps(O,indent=2))
