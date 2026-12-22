#!/usr/bin/env python3
"""Try the same exact obstruction with one physical mode allowed arbitrary rank."""
from pathlib import Path
import numpy as np,json
from flint import nmod_mat
from collections import Counter

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def R(A):return np.array(A.tolist(),np.int64)
def main():
 P=json.loads(Path('scout-D964-DPS48-binary-orbit-search-input.json').read_bytes())
 E=json.loads(Path('verify-D966-DPS48-binary-tight-saturated-palette.json').read_bytes())
 W=json.loads(Path('verify-D967-DPS48-binary-tight-inverse-filter.json').read_bytes())
 T=np.zeros((8,8,8),np.int64)
 for i,j,k in P['binary_target']:T[i,j,k]=1
 Q=np.array([[h>>a&1 for a in range(8)]for h in range(256)],np.int64)
 # Allow ranks 3 and 4 as long as their complete capacity weight is four.
 w=np.zeros(256,np.int64)
 for z in E['six_dual_constraints']:w+=(Q@Q[z['dual_functionals']].T%2).any(axis=1)
 X=[set()for _ in range(3)]
 for p,g in P['actions']:
  for i in np.flatnonzero(w==4):X[p[0]].add(g[0][i])
 C=[E["saturated_allowed"][0],sorted(X[1]),list(range(1,256))]
 print('permitted',list(map(len,C)),flush=True)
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
   S.append((x,Y))
  Inv.append(S)
 A=np.array([[C[a][int(i)]for a,i in enumerate(p)]for p in np.argwhere(O)],np.int64)
 print('dictionary',len(A),flush=True)
 if len(A)>15000:return
 V=Q[A];z=np.ones((len(A),len(A)),bool)
 for a,b,c in ((0,1,2),(1,0,2)):
  for x,Y in Inv[a]:
   J=np.flatnonzero(V[:,a]@Q[x]%2)
   G=V[J,c]@Y@V[J,b].T%2==1
   z[np.ix_(J,J)]&=~(G|G.T)
 np.fill_diagonal(z,False)
 with Path("scout-D984-DPS48-overweight-adjacency.bin").open("wb") as file:
  file.write(np.array([len(A)],dtype="<u4").tobytes())
  file.write(np.packbits(z,axis=1,bitorder="little").tobytes())
 print('degrees',Counter(map(int,z.sum(axis=0))),flush=True)
 alive=np.ones(len(A),bool)
 while True:
  J=np.flatnonzero(alive)
  if not len(J):break
  j=J[z[np.ix_(J,J)].sum(axis=0)<15]
  if not len(j):break
  alive[j]=False
 print('15-core',np.count_nonzero(alive),flush=True)
 O=dict(actual_atoms=len(A),graph_edges=int(z.sum())//2,max_degree=int(max(z.sum(axis=0))),core15_count=int(np.count_nonzero(alive)))
 f=Path('scout-D984-DPS48-binary-capacity-overweight.json');f.write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
