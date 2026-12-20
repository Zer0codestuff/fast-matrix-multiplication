"""Independent exact replay for the telescope certificates (including novel simultaneous cuts)."""
from pathlib import Path
from itertools import combinations
from math import comb
import argparse,json,numpy as np
from flint import fmpq_mat,nmod_mat
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('inputs',nargs='+');a=P.parse_args();M=65521
Z=np.loadtxt('C-FMM-223-Ballard-matroid-seed.txt',dtype='int64');p=Z[:,0];Z=Z[:,1:];A0=[Z,Z[p[p]],Z[p]]

def flat(T,axis):
 return np.moveaxis(T,axis,0).reshape(T.shape[axis],int(np.prod([T.shape[j] for j in range(3) if j!=axis])))
def Q(B):return fmpq_mat([[int(z) for z in v] for v in B.tolist()])
def cut(T,axis,u):
 u=np.asarray(u,dtype='int64');i=int(np.flatnonzero(u)[0]);d=len(u)
 S=np.zeros((d-1,d),dtype='int64')
 for k,j in enumerate(j for j in range(d) if j!=i):S[k,j]=u[i];S[k,i]=-u[j]
 return np.moveaxis(np.tensordot(S,np.moveaxis(T,axis,0),axes=(1,0)),0,axis)

def prim(T):return T//max(int(np.gcd.reduce(T.ravel())),1)
def restrict(T,S):
 for j,J in enumerate(S):T=np.take(T,J,axis=j)
 return T

def test(T,r):
 if r.get('trivial'):
  assert r['bound']<=0;return ('trivial',0)
 m=r['mode'];S=np.moveaxis(T,m,0);d,b,c=S.shape
 if 'flat' in r:
  z=Q(flat(T,m)).rank();assert z>=r['bound'];return ('flat',z)
 if r['test']=='saturated-square':
  assert d==r['bound']-1 and Q(flat(T,m)).rank()==d
  u=r['square'];I=list(combinations(range(d+1),2));pairs=[(i,j-1) for i,j in I];W=[]
  for i0,i1 in combinations(range(b),2):
   for j0,j1 in combinations(range(c),2):
    z=[]
    for i,j in pairs:
     x=int(S[i,i0,j0])*int(S[j,i1,j1])-int(S[i,i0,j1])*int(S[j,i1,j0]);
     if i!=j:x+=int(S[j,i0,j0])*int(S[i,i1,j1])-int(S[j,i0,j1])*int(S[i,i1,j0]);
     z.append(x)
    W.append(z)
  r0=fmpq_mat(W).rank();W.append([u[i]*u[j]*(1+int(i!=j)) for i,j in pairs]);assert fmpq_mat(W).rank()==r0
  return ('square',r0)
 V=r['projection'];sz=r['projected'];h=r['degree'];J=list(combinations(range(sz),h));K={z:i for i,z in enumerate(combinations(range(sz),h+1))}
 if V is not None:S=np.tensordot(np.array(V,dtype='int64'),S,axes=(1,0))
 X=np.zeros((len(K)*c,len(J)*b),dtype='int64')
 for j,word in enumerate(J):
  for i in range(sz):
   if i in word:continue
   k=K[tuple(sorted((*word,i)))];sign=(-1)**sum(t<i for t in word)
   X[k*c:k*c+c,j*b:j*b+b]=sign*S[i].T
 rr=nmod_mat(X.shape[0],X.shape[1],(X.ravel()%M).tolist(),M).rank();assert rr==r['rank'] and rr>(r['bound']-1)*comb(sz-1,h)
 return ('koszul',rr)

report={}
for f in a.inputs:
 for w in json.loads(Path(f).read_text()):
  C=w['certificate'];
  if not C:continue
  ids=w['ids'];T=np.einsum('ia,ib,ic->abc',*(U[ids] for U in A0));k=0;dd=[]
  for s in C['path']:
   T=restrict(T,s['coords']);assert tuple(s['shape'])==T.shape
   m=s['drop_axis'];r=Q(flat(T,m)).rank();qs=s.get('joint_cuts') or [(s['cut_axis'],s['vector'])];assert r==s['flat_before']
   for ax,v in qs:assert ax!=m;T=prim(cut(T,ax,v))
   r1=Q(flat(T,m)).rank();assert r1==s['flat_after'] and r1<r;k+=r-r1;dd.append(r-r1)
  T=restrict(T,C['leaf_projection']);assert tuple(C['tensor_shape'])==T.shape
  last=test(T,C['test']);assert k+C['test']['bound']==11
  report.setdefault(str(w['mask']),[]).append(dict(source=f,drops=dd,leaf=last));print(w['mask'],dd,last,flush=True)
Path(a.out).write_text(json.dumps(report,indent=2))
