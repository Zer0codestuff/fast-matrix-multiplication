#!/usr/bin/env python3
"""Replay the exact no-16 theorem in the physical-rank-two model (no SAT, numerical LP, or search dependencies)."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import product
from flint import nmod_mat
from collections import Counter

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def ar(A):return np.array(A.tolist(),np.int64)
def main():
 E0=Path('verify-D961-DPS48-universal-binary-residual.json')
 E1=Path('scout-D964-DPS48-binary-orbit-search-input.json')
 E2=Path('verify-D966-DPS48-binary-tight-saturated-palette.json')
 E,S,F=[json.loads(P.read_bytes())for P in (E0,E1,E2)]
 T=np.zeros(4096,np.int64)
 for i,v in E['full_integral_nonzero_residual']:T[i]=v
 T=T.reshape(16,16,16)%2
 C=E['binary_concise_axes'];T0=T[np.ix_(*C)]
 assert set(map(tuple,np.argwhere(T0)))==set(map(tuple,S['binary_target']))
 Bits=np.array([[h>>a&1 for a in range(8)]for h in range(256)],np.int64)
 W=np.zeros((3,256,16),np.int64);A=[]
 for a in range(3):
  B,n=nm(T.swapaxes(0,a).reshape(16,256).T.copy()).rref()
  assert n==8
  R=ar(B)[:8]
  assert np.array_equal(R[:,C[a]],np.eye(8,dtype=np.int64))
  W[a]=Bits@R%2
  rank=[nm(v.reshape(4,4)).rank()for v in W[a]]
  A.append([i for i in range(1,256)if rank[i]<=2])
 assert A==S['allowed']
 H=T0.reshape(8,8,8)
 base=np.einsum('ai,ijk->ajk',Bits,H)%2
 exact_count=Counter()
 weights=np.zeros(256,np.int64)
 functions=set()
 for r in F['six_dual_constraints']:
  U=r['dual_functionals'];assert r['weight']==1
  assert [nm(base[x]).rank()for x in U]==[8]*len(U)
  if len(U)==3:
   assert U[0]^U[1]==U[2]
   assert r['rhs']==12
   weights+=(Bits@Bits[U[:2]].T%2).any(axis=1)
  else:
   assert len(U)==1 and r['rhs']==8
   weights+=Bits@Bits[U[0]]%2
  exact_count[len(U)]+=1
  functions.update(U)
 assert exact_count=={1:2,3:4}
 assert max(weights[a]for a in A[0])==4
 assert sum(r['rhs']for r in F['six_dual_constraints'])==64

 # Check tensor-invariance and the rank-two alphabets of every serialized symmetry.
 Z=[set(h)for h in A];Q=[set(),set(),set()]
 for p,v in S['actions']:
  assert sorted(p)==[0,1,2]
  v=np.array(v,np.int64)
  for a in range(3):
   assert sorted(map(int,v[a]))==list(range(256))
   B=Bits@Bits[v[a,1<<np.arange(8)]]%2
   assert np.array_equal(B,Bits[v[a]])
   assert {int(v[a,i])for i in A[a]}==set(A[p[a]])
  L=[Bits[v[a,1<<np.arange(8)]] for a in range(3)]
  K=np.einsum('ijk,ia,jb,kc->abc',H,*L)%2
  assert np.array_equal(K.transpose(*np.argsort(p)),H)
  a=p[0]
  bad={int(v[0,i])for i in A[0]if weights[i]<4}
  Z[a]-=bad
  vv=np.argsort(v[0])
  for x in functions:
   Q[a].add(sum(((x&int(vv[1<<h])).bit_count()%2)<<h for h in range(8)))
 assert list(map(len,Z))==[58]*3 and list(map(len,Q))==[12]*3
 Z=[sorted(v)for v in Z]
 order=[(0,1,2),(1,0,2),(2,1,0)]
 inv=[];keep=np.ones((58,58,58),bool)
 for a in range(3):
  U=order[a];K=H.transpose(*U)
  J=[Bits[Z[i]]for i in U]
  pairs=[]
  for x in sorted(Q[a]):
   B=np.einsum('i,ijk->jk',Bits[x],K)%2
   E=ar(nm(B).inv());assert np.array_equal(B@E%2,np.eye(8,dtype=np.int64))
   z=keep.transpose(*U)
   z&=~(J[0]@Bits[x]%2==1)[:,None,None]|(J[1]@E.T@J[2].T%2==1)[None,:,:]
   pairs.append((x,E))
  inv.append(pairs)
 atoms=np.array([[Z[a][int(i)]for a,i in enumerate(r)]for r in np.argwhere(keep)],np.int64)
 assert len(atoms)==1312
 L=Bits[atoms]
 gr=np.ones((len(atoms),len(atoms)),bool)
 for a in range(3):
  a0,b,c=order[a]
  for x,E in inv[a]:
   J=np.flatnonzero(L[:,a0]@Bits[x]%2)
   R=(L[J,c]@E@L[J,b].T%2).astype(bool)
   assert np.all(np.diag(R))
   gr[np.ix_(J,J)]&=~(R|R.T)
 np.fill_diagonal(gr,False)
 degrees=Counter(map(int,gr.sum(axis=0)))
 assert max(degrees)==13 and int(gr.sum())==8640
 C0=dict(source_pins=[(P.name,hashlib.sha256(P.read_bytes()).hexdigest())for P in (E0,E1,E2)],
     allowed_physical_rank_two=73,all_exact_symmetry_rechecks=len(S['actions']),
     total_required_capacity=64,capacity_per_allowed_factor_inside_support=4,
     averaged_capacity_per_factor_outside_support='2*(1/2)+4*(3/4)=4',
     compatible_factor_counts=list(map(len,Z)),tight_invertible_slices_per_mode=list(map(len,Q)),
     dictionary_count=len(atoms),compatible_edges=int(gr.sum())//2,max_compatible_degree=max(degrees),
     vertex_degrees=sorted(degrees.items()),max_possible_clique_from_degree=max(degrees)+1,clique_size_required=16)
 P0=Path('verify-D969-DPS48-binary-physical-rank-two-obstruction.json')
 s=json.dumps(C0,indent=2)+'\n';P0.write_text(s)
 print(hashlib.sha256(s.encode()).hexdigest(),C0,flush=True)
if __name__=='__main__':main()
