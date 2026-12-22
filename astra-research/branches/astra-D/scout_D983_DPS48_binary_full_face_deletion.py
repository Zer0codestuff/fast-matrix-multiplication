#!/usr/bin/env python3
"""Orbit-by-orbit check of equality cases after deleting one mode-0 factor."""
from pathlib import Path
import numpy as np,json
from itertools import product
from flint import nmod_mat
from collections import Counter

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def R(A):return np.array(A.tolist(),np.int64)
def main():
 P=json.loads(Path('scout-D964-DPS48-binary-orbit-search-input.json').read_bytes())
 E=json.loads(Path('scout-D974-DPS48-binary-deletion-Aonly.json').read_bytes())
 Tight={d['deleted']:d for d in json.loads(Path('scout-D977-DPS48-binary-deletion-full-face.json').read_bytes())}
 H=np.zeros((8,8,8),np.int64)
 for i,j,k in P['binary_target']:H[i,j,k]=1
 Q=np.array([[h>>a&1 for a in range(8)]for h in range(256)],np.int64)
 D=(np.einsum('ai,ijk->ajk',Q,H)%2)
 G=[np.array(A[0])for p,A in P['actions']if p[0]==0]
 for O in E:
  y=O['deleted'];S=O['dual_results'][0]
  if S['result']!='14':continue
  C=np.array(O['quotient_matrix'],np.int64);assert C.shape==(7,8)
  reps=[i for i in range(1,256)if i<(i^y)]
  assert len(reps)==127
  M=[g for g in G if g[y]==y]
  W=[]
  def lift(x):return int(((Q[x,:7]@C)%2)@np.array([1<<j for j in range(8)],np.int64))
  for d in S['dual']:
   A=list(map(lift,d['slices']))
   assert all(int(x&y).bit_count()%2==0 and nm(D[x]).rank()==8 for x in A)
   assert len(A)==1 and d['required']==8 or len(A)==3 and d['required']==12
   W.append((A,d['weight']))
  possible=set(reps);tight=set()
  for g in M:
   Gi=np.argsort(g)
   def trans(x):return sum(((x&int(Gi[1<<j])).bit_count()%2)<<j for j in range(8))
   J=[([trans(x)for x in A],w)for A,w in W]
   weight={u:sum(w for A,w in J if any((u&x).bit_count()%2==1 for x in A))for u in reps}
   assert max(weight.values())==S['den']
   possible={i for i in possible if weight[i]==S['den']}
   tight.update(x for A,w in J for x in A)
  if y in Tight:
   for e in Tight[y]['tight']:tight.add(lift(e['functional']))
   excluded={o['mask']for o in Tight[y]['excluded']}
   def q(x):return int((C@Q[x]%2)@np.array([1<<j for j in range(7)],np.int64))
   possible={i for i in possible if q(i)not in excluded}
  Z=np.array(sorted(possible),np.int64)
  K=np.ones((len(Z),255,255),np.bool_)
  for x in tight:
   Inv=R(nm(D[x]).inv())
   act=(Q[Z]@Q[x]%2==1)
   ok=(Q[1:]@Inv.T@Q[1:].T%2==1)
   K&=~act[:,None,None]|ok[None,:,:]
  cand=np.array([[Z[a],b+1,c+1]for a,b,c in np.argwhere(K)],np.int64)
  print('deleted',y,'orbit',O['orbit_length'],'factor count',len(Z),'tight slices',len(tight),'self dictionary',len(cand),flush=True)
  if len(cand)>20000:continue
  V=Q[cand]
  X=np.ones((len(cand),len(cand)),np.bool_)
  for x in sorted(tight):
   Inv=R(nm(D[x]).inv());i=np.flatnonzero(V[:,0]@Q[x]%2)
   R0=(V[i,2]@Inv@V[i,1].T%2).astype(bool)
   X[np.ix_(i,i)]&=~(R0|R0.T)
  np.fill_diagonal(X,False)
  with Path("scout-D983-DPS48-deletion-"+str(y)+"-graph.bin").open("wb") as file:
   file.write(np.array([len(cand)],dtype="<u4").tobytes())
   file.write(np.packbits(X,axis=1,bitorder="little").tobytes())
  sums=np.sum(X,axis=0);print('max degree',max(sums),'edges',sum(sums)//2,flush=True)
  alive=np.ones(len(cand),bool)
  for _ in range(len(cand)):
   a=np.flatnonzero(alive)
   if not len(a):break
   to_remove=a[X[np.ix_(a,a)].sum(axis=0)<13]
   if not len(to_remove):break
   alive[to_remove]=False
  print('13-core residual',np.count_nonzero(alive),flush=True)
  P0=dict(deleted_display=y,factor_palette=list(map(int,Z)),tight_nonzero_slices=sorted(tight),terms=len(cand),compatible_edges=int(sum(sums)//2),
       max_degree=int(max(sums)),size_13_core=int(np.count_nonzero(alive)))
  f=Path('scout-D983-DPS48-deletion-'+str(y)+'-certificate.json')
  f.write_text(json.dumps(P0,indent=2)+'\n')
if __name__=='__main__':main()
