#!/usr/bin/env python3
"""Capped or non-overweight variants: exploit exact atom orbits before local coloring."""
from pathlib import Path
import numpy as np,json
from flint import nmod_mat
from collections import Counter
import argparse

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def R(A):return np.array(A.tolist(),np.int64)

def main(av):
 P=json.loads(Path('scout-D964-DPS48-binary-orbit-search-input.json').read_bytes())
 E=json.loads(Path('verify-D966-DPS48-binary-tight-saturated-palette.json').read_bytes())
 W=json.loads(Path('verify-D967-DPS48-binary-tight-inverse-filter.json').read_bytes())
 T=np.zeros((8,8,8),np.int64)
 for i,j,k in P['binary_target']:T[i,j,k]=1
 Q=np.array([[h>>a&1 for a in range(8)]for h in range(256)],np.int64)
 w=np.zeros(256,np.int64)
 for z in E['six_dual_constraints']:w+=(Q@Q[z['dual_functionals']].T%2).any(axis=1)
 X=[set()for _ in range(3)]
 for p,g in P['actions']:
  for i in np.flatnonzero(w==4):X[p[0]].add(g[0][i])
 C=[E['saturated_allowed'][a] if av.caps>a else sorted(X[a])for a in range(2)]+[list(range(1,256))]
 Z=[Q[I]for I in C];O=np.ones(tuple(map(len,C)),bool)
 Inv=[]
 for a,pr in enumerate(((0,1,2),(1,0,2))):
  A,B,E0=[Z[l]for l in pr];M=T.transpose(pr).copy()
  S=[]
  for x in W['tight_rank8_functionals'][a]:
   Y=R(nm(np.einsum('i,ijk->jk',Q[x],M)%2).inv())
   act=A@Q[x]%2==1
   pair=B@Y.T@E0.T%2==1
   O.transpose(pr)[:]&=~act[:,None,None]|pair[None,:,:]
   S.append((x,pair))
  Inv.append(S)
 A=np.array([[C[a][int(i)]for a,i in enumerate(p)]for p in np.argwhere(O)],np.int64)
 V=Q[A]
 Ix={tuple(map(int,u)):i for i,u in enumerate(A)}
 # Any two constrained axes may be swapped iff their domains coincide.
 U=[]
 for p,G in P['actions']:
  if p[2]!=2 or av.caps==1 and p[0]!=0:continue
  U.append([tuple(p),np.array(G,np.int64)])
 T0=[]
 seen=np.zeros(len(A),bool)
 for i,a in enumerate(A):
  if seen[i]:continue
  O0=set()
  for p,G in U:
   v=[0]*3
   for j in range(3):v[p[j]]=int(G[j,a[j]])
   O0.add(Ix[tuple(v)])
  seen[list(O0)]=True
  T0.append((i,len(O0)))
 assert sum(n for i,n in T0)==len(A)
 print('atom reps',len(T0),'dictionary',len(A),flush=True)
 M=[]
 for a,b,c in ((0,1,2),(1,0,2)):
  for x,C0 in Inv[a]:
   active=V[:,a]@Q[x]%2==1
   ii={x:i for i,x in enumerate(C[b])};jj={x:i for i,x in enumerate(C[c])}
   Ib=np.array([ii[x]for x in A[:,b]],np.int64)
   Ic=np.array([jj[x]for x in A[:,c]],np.int64)
   M.append((active,Ib,Ic,C0))
 def adjacent(i,J):
  stay=np.ones(len(J),np.bool_)
  for act,B,C,Y in M:
   if not act[i]:continue
   stay&=(~act[J]|(~Y[B[i],C[J]]&~Y[B[J],C[i]]))
  return stay&(J!=i)
 def color(N0):
  U=N0.copy();n=0
  while len(U):
   I=U.copy();Z=[]
   while len(I):
    p=I[0];Z.append(p)
    I=I[(~adjacent(p,I))&(I!=p)]
   U=np.setdiff1d(U,np.array(Z,np.int64),assume_unique=True)
   n+=1
  return n
 BIG=[];info=[]
 for h,(i,sz) in enumerate(T0):
  L=np.arange(len(A))
  J=L[adjacent(i,L)]
  n=color(J)
  info.append([i,sz,len(J),n])
  if n>=15:
   BIG.append((i,n));print('unresolved root',i,n,len(J),flush=True)
   if av.persist_graphs:
    B=np.stack([adjacent(k,J)for k in J])
    assert np.array_equal(B,B.T) and not np.any(np.diag(B))
    with Path('D986-neighborhood-'+str(av.caps)+'-'+str(i)+'.bin').open('wb')as f:
     f.write(np.array([len(J)],dtype='<u4').tobytes())
     f.write(np.packbits(B,axis=1,bitorder='little').tobytes())
  if (h+1)%24==0 or h==len(T0)-1:print('step',h+1,'max colors',max(r[-1]for r in info),flush=True)
 P0=dict(physical_caps=av.caps,dictionary=len(A),graph_representatives=info,unresolved=BIG)
 O=Path('scout-D986-DPS48-binary-nonheavy-root-orbits-'+str(av.caps)+'.json');O.write_text(json.dumps(P0,indent=2)+'\n')
 print('unresolved',len(BIG),flush=True)
if __name__=='__main__':
 P=argparse.ArgumentParser();P.add_argument('--caps',type=int,default=1);P.add_argument('--persist-graphs',action='store_true');main(P.parse_args())
