#!/usr/bin/env python3
"""Find which full DPS physical atom permutations persist on generic incidence tori."""
from pathlib import Path
import numpy as np,json
from verify_D948_DPS48_explicit_palette_torus import model
from flint import nmod_mat
from itertools import product
p=1009
I=np.eye(16,dtype=np.int64).reshape(16,4,4)
def mat(A):return nmod_mat(*A.shape,A.reshape(-1).tolist(),p)
def eval_(f,x,y):
 return sum(int(a.numerator)*pow(int(a.denominator),-1,p)*pow(x,i,p)*pow(y,j,p)for (i,j),a in f.to_dict().items())%p
def main():
 t0=model()
 ss=[((7,13),(2,5),(11,19)),((2,5),(20,21),(11,31)),((7,9),(3,17),(25,49))]
 vals=[]
 for s in ss:
  F=[]
  for a,(x,y) in enumerate(s):
   U=[]
   for u,v,d in t0[a][-1]:
    u0=np.array([eval_(f,x,y)for f in u]);v0=np.array([eval_(f,x,y)for f in v])
    U.append(np.outer(u0,v0)*pow(eval_(d,x,y),-1,p)%p)
   F.append(np.stack(U))
  vals.append(F)
 PD=Path('scout-D913-DPS48-profile-symmetry-tangent.json')
 D=json.loads(PD.read_bytes())
 Z=sorted(Path('.').glob('scout-D882-DPS48-axis-reflection-*json'))
 H=json.loads(Z[0].read_bytes())['term_permutation']
 R=[]
 for A in D['orbit']:
  if A['odd']:continue
  Q=json.loads(Path(A['label']).read_bytes())['term_permutation']
  perm=[Q[H[i]]for i in range(32)]
  yes=True;cache=[]
  for v in vals:
   M=[]
   for B in v:
    T=(I[:,None]@B[None]-B[None,perm]@I[:,None]).reshape(16,-1).T
    V,n=mat(T.copy()%p).nullspace()
    g=np.array(V.tolist(),np.int64)[:,0].reshape(4,4)
    if n!=1 or mat(g.copy()%p).rank()!=4:
     yes=False;break
    M.append(g.tolist())
   if not yes:break
   cache.append(M)
  if yes:
   r=dict(label=A['label'],paired_outer_permutation=perm,core_permutation=[Q[H[i]]for i in range(32,48)],
      base_profile_action=A['modular_profile_action'],core_tangent_positive=A['core_tangent_positive'],witnesses=cache)
   R.append(r)
   print('persistent candidate',A['label'],r['core_permutation'],r['core_tangent_positive'],flush=True)
 f=Path('scout-D949-DPS48-generic-torus-symmetries.json')
 f.write_text(json.dumps(dict(prime=p,shape=ss,symmetries=R),indent=2)+'\n')
 print('persistent count',len(R),flush=True)
if __name__=='__main__':main()
