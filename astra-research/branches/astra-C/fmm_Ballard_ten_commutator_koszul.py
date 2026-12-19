"""Modular exact rank lower certificates from Koszul flattenings of normalized commutator 2-forms."""
from pathlib import Path
from itertools import combinations, product
from math import comb
import argparse, numpy as np, json,random
from fmm_ballard_standard_cyclic_two_fixed import seed
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--skip',default='');P.add_argument('--tries',type=int,default=5);a=P.parse_args();p=65521;rng=random.Random(471)
F,U=seed();t=[np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]];term=np.concatenate(t)
try:excluded={tuple(q) for q in json.loads(Path(a.skip).read_text())}
except (ValueError,FileNotFoundError):excluded=set()
J=json.loads(Path(a.source).read_text())['survivors']
def piv(A,stop=10**9):
 R=A.copy()%p;cc=[];rr=np.arange(A.shape[0]);n=0
 for j in range(R.shape[1]):
    z=np.flatnonzero(R[n:,j]);
    if len(z)==0:continue
    i=n+z[0];R[[i,n]]=R[[n,i]];rr[[i,n]]=rr[[n,i]];cc.append(j)
    R[n,j:]=(R[n,j:]*pow(int(R[n,j]),-1,p))%p
    R[n+1:,j:]=(R[n+1:,j:]-R[n+1:,j,None]*R[n,j:][None,:])%p
    n+=1
    if n==min(R.shape[0],stop):break
 return rr[:n],cc

def inverse(X):
 n=X.shape[0];A=np.hstack((X.copy(),np.eye(n,dtype='int64')))%p
 for i in range(n):
    z=np.flatnonzero(A[i:,i]);
    if len(z)==0:return
    t=i+z[0];A[[i,t]]=A[[t,i]];A[i]=(A[i]*pow(int(A[i,i]),-1,p))%p
    y=A[:,i].copy();y[i]=0;A=(A-y[:,None]*A[i][None,:])%p
 assert np.array_equal(A[:,:n],np.eye(n,dtype='int64'))
 return A[:,n:]

def wedge_matrix(Q,k,d,n):
 L=list(combinations(range(k),d));R={J:i for i,J in enumerate(combinations(range(k),d+2))};A=np.zeros((len(R)*n,len(L)*n),dtype=np.int64)
 for i,J1 in enumerate(L):
  for ij,M in Q.items():
   if set(ij)&set(J1):continue
   j=R[tuple(sorted((*J1,*ij)))];sg=(-1)**sum(x>y for x in ij for y in J1)
   A[j*n:(j+1)*n,i*n:(i+1)*n]=(M if sg==1 else (-M)%p)
 return A
out=[];count=0
for ix,g in enumerate(J):
 ids=g['ids'];r=g['goal']
 if tuple(ids) in excluded:continue
 W=[term[ids,j,:].T for j in range(3)];R=[piv(X.T)[1] for X in W];W=[X[I,:] for X,I in zip(W,R)];test=False;done=False
 for m in range(3):
  X,Y,Z=[W[(m+j)%3] for j in range(3)]
  d,by,cz=X.shape[0],Y.shape[0],Z.shape[0]
  for n in range(min(by,cz),5,-1):
   s=r-n
   KK=[(k,dg,comb(k,dg+1)*s) for k in range(d-1,2,-1) for dg in set(((k-2)//2,(k-1)//2)) if min(comb(k,dg+2),comb(k,dg))*n>comb(k,dg+1)*s]
   if not KK:continue
   test=True
   for it in range(a.tries):
    PY=list(range(n)) if it==0 else sorted(rng.sample(range(by),n));PZ=list(range(n)) if it==0 else sorted(rng.sample(range(cz),n));
    U0=np.einsum('ir,jr,kr->ijk',X,Y[PY,:],Z[PZ,:])%p
    v=np.array([rng.randint(-3,3) for _ in range(d)],dtype=np.int64);A=np.einsum('i,ijk->jk',v,U0)%p;inv=inverse(A)
    if inv is None:continue
    D=U0@inv%p
    for k,dg,t in KK:
     for sel0 in range(2):
      ii=list(range(k)) if sel0==0 else sorted(rng.sample(range(d),k));T=D[ii,:,:]
      Q={(i,j):(T[i]@T[j]-T[j]@T[i])%p for i,j in combinations(range(k),2)}
      M=wedge_matrix(Q,k,dg,n);rows,cols=piv(M,t+1)
      if len(cols)>=t+1:
       obj=dict(case=ix,ids=ids,mode=m,coordinates=[R[m],[R[(m+1)%3][j] for j in PY],[R[(m+2)%3][j] for j in PZ]],anchor=v.tolist(),sel=ii,p=dg,field=p,threshold=t+1,rows=rows.tolist(),cols=cols)
       out.append(obj);Path(a.out).write_text(json.dumps(out,indent=2));print(ix,n,k,dg,t+1,flush=True);done=True;break
     if done:break
    if done:break
   if done:break
  if done:break
 if test:count+=1
print('tested',count,'proved',len(out),flush=True);Path(a.out).write_text(json.dumps(out,indent=2))
