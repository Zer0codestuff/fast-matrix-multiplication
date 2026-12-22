#!/usr/bin/env python3
"""Compare the all-unit exceptional residual with the middle slope reached by Li."""
from pathlib import Path
import numpy as np,json
from itertools import product
from flint import fmpq as Q,fmpq_poly,fmpq_mat,nmod_mat
from verify_D873_DPS48_full_tangent import mod
def ex(a,r,D):
 C=np.empty((32,4,4),object)
 for j,Z in enumerate(D[a]['slot_limits']):
  d=fmpq_poly([Q(x)for x in Z['den']])(r)
  for k,V in enumerate(Z['num']):C[j].flat[k]=fmpq_poly([Q(x)for x in V])(r)/d
 return C
def main():
 E=json.loads(Path('verify-D956-DPS48-exterior-exceptional-divisor.json').read_bytes())['axes']
 P=json.loads(Path('scout-D913-DPS48-profile-symmetry-tangent.json').read_bytes())
 F=sorted(Path('.').glob('scout-D882-DPS48-axis-reflection-*json'))
 H=json.loads(F[0].read_bytes())['term_permutation'];prime=1009
 Id=np.eye(16,dtype=np.int64).reshape(16,4,4)
 def mm(X,p):return np.array([int(v.numerator)*pow(int(v.denominator),-1,p)%p for v in X.flat],np.int64).reshape(X.shape)
 Z0=[ex(a,1,E)for a in range(3)];Z=mm(np.stack(Z0),prime)
 for r0,r2 in product([1,-1],repeat=2):
  r=[r0,-1,r2];V0=[ex(a,r[a],E)for a in range(3)];V=mm(np.stack(V0),prime)
  for O in P['orbit']:
   q=json.loads(Path(O['label']).read_bytes())['term_permutation']
   odd=O['odd']
   if not odd:q=[q[H[i]]for i in range(48)]
   q=q[:32]
   # Reflection of modes U,V swaps the two outer physical vertices (0,2).
   k=[2,1,0]if odd else [0,1,2]
   MM=[]
   for a in range(3):
    X=(V[a].transpose(0,2,1)if odd else V[a]);Y=Z[k[a],q]
    M=(Id[:,None]@X[None]-Y[None]@Id[:,None]).reshape(16,512).T
    D,n=mod(M.copy()%prime,prime).nullspace()
    if n!=1:break
    B=np.array([int(D[h,0])for h in range(16)],np.int64).reshape(4,4)
    if mod(B,prime).rank()!=4:break
    X=(V0[a].transpose(0,2,1)if odd else V0[a]);Y=Z0[k[a]][q]
    M=(Id.astype(object)[:,None]@X[None]-Y[None]@Id.astype(object)[:,None]).reshape(16,512).T
    from sympy import Matrix
    G=Matrix([[str(v)for v in r]for r in M]).nullspace()
    if len(G)!=1:break
    B=Matrix(4,4,list(G[0]));assert B.det()
    assert all(B*Matrix([[str(k)for k in u]for u in x])==Matrix([[str(k)for k in u]for u in y])*B for x,y in zip(X,Y))
    MM.append(list(map(str,B)))
   if len(MM)==3:
    o=dict(source_slopes=r,target_slopes=[1,1,1],absolute_vertex_permutation=k,transpose=odd,outer_permutation=q,exact_gauges=MM)
    print('MATCH',o,flush=True)
    Path('scout-D991-DPS48-triple-exceptional-slope-orbit.json').write_text(json.dumps(o,indent=2)+'\n')
    return
 print('none',flush=True)
if __name__=='__main__':main()
