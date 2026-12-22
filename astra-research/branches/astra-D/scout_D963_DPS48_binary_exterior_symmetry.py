#!/usr/bin/env python3
"""All physical permutation symmetries inherited by D961 from the 32 exterior arrays."""
from pathlib import Path
import numpy as np,json
from itertools import permutations,product
from flint import fmpq as Q,fmpq_poly

def base():
 D=json.loads(Path('verify-D956-DPS48-exterior-exceptional-divisor.json').read_bytes())['axes']
 P=[]
 for a in range(3):
  C=[]
  for q in D[a]['slot_limits']:
   d=fmpq_poly([Q(w)for w in q['den']])(1)
   A=[fmpq_poly([Q(w)for w in v])(1)/d for v in q['num']]
   assert all(f.denominator==1 for f in A)
   C.append(A)
  P.append(np.array(C,np.int64).reshape(32,4,4)%2)
 return np.array(P,np.int64)
def main():
 P=base();V=np.array([[i>>k&1 for k in range(4)]for i in range(16)],np.int64)
 def dyad(A):
  i=next(i for i in range(4)if np.any(A[:,i]))
  j=next(j for j in range(4)if np.any(A[j]))
  return [int(A[:,i]@np.array([1,2,4,8])),int(A[j]@np.array([1,2,4,8]))]
 U=np.array([[dyad(a)for a in M]for M in P],np.int64)
 assert all(len(set(map(tuple,v)))==32 for v in U)
 D={}
 for a,b,no in product(range(3),range(3),range(2)):
  X=U[a,:,::-1] if no else U[a]
  Y=U[b]
  T=np.full(256,-1,np.int64);T[(Y[:,0]<<4)+Y[:,1]]=np.arange(32)
  L=[]
  for z in permutations(range(1,16),4):
   A=np.array(z,np.int64)
   if (A[0]^A[1]^A[2]^A[3])==0 or any((A[i]^A[j])==A[k]for i,j,k in [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]):continue
   L.append(z)
  N=np.array(L,np.int64);assert len(N)==20160
  S=V[N].transpose(0,2,1)
  A0=(np.einsum('tij,kj->tki',S,V)%2)@np.array([1,2,4,8])
  A1=np.argsort((np.einsum('ki,tij->tkj',V,S)%2)@np.array([1,2,4,8]),axis=1)
  R=T[(A0[:,X[:,0]]<<4)+A1[:,X[:,1]]]
  best={}
  for ix in np.flatnonzero(np.all(R>=0,axis=1)):
   rp=tuple(map(int,R[ix]))
   assert rp not in best
   best[rp]=S[ix].tolist()
  D[a,b,no]=best
  print(a,b,no,len(best),flush=True)
 O=[]
 for no in range(2):
  for k in range(3):
   axes=[(k+a)%3 if not no else (k-a)%3 for a in range(3)]
   L=[D[a,b,no]for a,b in enumerate(axes)]
   I=sorted(set(L[0])&set(L[1])&set(L[2]))
   for q in I:O.append(dict(vertex_axis_permutation=axes,transpose_each=bool(no),outer_permutation=q,physical_gauges=[v[q]for v in L]))
   print('match',no,axes,len(I),flush=True)
 f=Path('scout-D963-DPS48-binary-exterior-symmetry.json')
 f.write_text(json.dumps(O,indent=2)+'\n')
 print('total',len(O),flush=True)
if __name__=='__main__':main()
