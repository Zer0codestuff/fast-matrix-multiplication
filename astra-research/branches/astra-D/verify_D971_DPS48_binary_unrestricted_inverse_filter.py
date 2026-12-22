#!/usr/bin/env python3
"""Every atom active in a rank-tight invertible slice has dual-pair self-pairing one."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import product
from flint import nmod_mat

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def ar(A):return np.array(A.tolist(),np.int64)
def main():
 P=json.loads(Path('scout-D964-DPS48-binary-orbit-search-input.json').read_bytes())
 D=json.loads(Path('verify-D971-DPS48-unrestricted-tight-saturated-palette.json').read_bytes())
 K=np.zeros((8,8,8),np.int64)
 for i,j,k in P['binary_target']:K[i,j,k]=1
 Q=np.array([[h>>a&1 for a in range(8)]for h in range(256)],np.int64)
 eq0={x for r in D['six_dual_constraints'] for x,q in zip(r['dual_functionals'],r['rank_values']) if q==8}
 assert len(eq0)>=2
 GA=[set()for _ in range(3)]
 for p,G in P['actions']:
  a=p[0];G0=np.argsort(np.array(G[0]))
  for x in eq0:
   y=sum(((int(G0[1<<j])&x).bit_count()%2)<<j for j in range(8))
   assert y
   GA[a].add(y)
 A=D['saturated_allowed'];spaces=[Q[np.array(o)]for o in A]
 assert len({len(U)for U in A})==1
 valid=np.ones(tuple(map(len,A)),np.bool_)
 I=[([0,1,2],(0,1,2)),([1,0,2],(1,0,2)),([2,1,0],(2,1,0))]
 for a,(ids,per) in enumerate(I):
  Aa,Ab,Ac=[spaces[b]for b in ids]
  M=K.transpose(*per).copy()
  Z0=valid.transpose(*per)
  for x in sorted(GA[a]):
   B=np.einsum('i,ijk->jk',Q[x],M)%2
   assert nm(B).rank()==8
   Inv=ar(nm(B).inv())
   mask=Aa@Q[x]%2==1
   pair=Ab@Inv.T@Ac.T%2==1
   Z0&=(~mask[:,None,None]|pair[None,:,:])
  print('axis',a,'rank8-tight',len(GA[a]),'surviving atoms',np.count_nonzero(valid),flush=True)
 V=[[A[a][j]for a,j in enumerate(i)]for i in np.argwhere(valid)]
 print('surviving per axis:',[len({r[a]for r in V})for a in range(3)],'all triples',len(V),flush=True)
 O=dict(source='D971',tight_rank8_functionals=[sorted(U)for U in GA],after_local_inverse_pairing=V)
 f=Path('verify-D971-DPS48-unrestricted-tight-inverse-filter.json')
 s=json.dumps(O,indent=2)+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
