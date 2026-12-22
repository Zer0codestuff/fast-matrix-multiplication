#!/usr/bin/env python3
"""Replay six exact capacity inequalities and use all certified physical permutations."""
from pathlib import Path
import numpy as np,json,hashlib
from itertools import combinations
from flint import nmod_mat

def nm(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),2)
def main():
 P=json.loads(Path('scout-D964-DPS48-binary-orbit-search-input.json').read_bytes())
 D=json.loads(Path('scout-D970-DPS48-unrestricted-capacity-dual-axis0.json').read_bytes())
 K=np.zeros((8,8,8),np.int64)
 for i,j,k in P['binary_target']:K[i,j,k]=1
 Q=np.array([[h>>a&1 for a in range(8)]for h in range(256)],np.int64)
 F=list(range(1,256));assert F==D['allowed_factor_bitmasks']
 X=(Q@K.reshape(8,64)%2).reshape(256,8,8)
 L=Q@Q[F].T%2
 M=[nm(v).rank()for v in X]
 w={tuple(r['coefficients']):(r['rhs'],r['weight'])for r in D['weighted_constraints']}
 ids={}
 for g in range(1,256):
  I=tuple(map(int,np.flatnonzero(L[g])))
  if I in w and w[I][0]==M[g]:ids[I]=[g]
 for g,h in combinations(range(1,256),2):
  k=g^h
  if k<h:continue
  I=tuple(map(int,np.flatnonzero(L[g]|L[h])))
  if I in w and sum((M[g],M[h],M[k]))==2*w[I][0]:ids[I]=[g,h,k]
 assert len(ids)==len(w)
 weight=np.zeros((256,),np.int64)
 for I,z in w.items(): 
  for j in I:weight[F[j]]+=z[1]
 assert max(weight)==4 and sum(r*v for r,v in w.values())==56
 allowed=[set(F)for a in range(3)]
 exact=[]
 # Every symmetry was checked against all 512 binary coefficients in D964.
 H=set()
 for p,G in P['actions']:
  q=p[0];f=tuple(G[0]);H.add((q,f))
  bad={f[i]for i in F if weight[i]<4}
  allowed[q]-=bad
  exact.append((q,len(bad)))
 print('all-tight alphabets',list(map(len,allowed)),[sorted(I)for I in allowed],flush=True)
 O=dict(source='D961',symmetries_verified_in_orbit_input=len(P['actions']),exact_bound_16=int(sum(r*v for r,v in w.values())//4),
     six_dual_constraints=[dict(dual_functionals=ids[I],rank_values=[M[x]for x in ids[I]],rhs=r,weight=g)for I,(r,g)in w.items()],
     initial_allowed=[F]*3,saturated_allowed=[sorted(I)for I in allowed],old_axis0_lengths=weight.tolist())
 f=Path('verify-D971-DPS48-unrestricted-tight-saturated-palette.json')
 s=json.dumps(O,indent=2)+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest(),len(H),flush=True)
if __name__=='__main__':main()
