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
 P=json.loads(Path('scout-D963-DPS48-binary-exterior-symmetry.json').read_bytes());prime=1009
 Id=np.eye(16,dtype=np.int64).reshape(16,4,4)
 def mm(X,p):return np.array([int(v.numerator)*pow(int(v.denominator),-1,p)%p for v in X.flat],np.int64).reshape(X.shape)
 Z0=[ex(a,1,E)for a in range(3)];Z=mm(np.stack(Z0),prime)
 for r0,r2 in product([1,-1],repeat=2):
  r=[r0,-1,r2];V0=[ex(a,r[a],E)for a in range(3)];V=mm(np.stack(V0),prime)
  VV=np.einsum('ahij,alji->ahl',V,V)%prime
  ZZ=np.einsum('ahij,alji->ahl',Z,Z)%prime
  for O in P:
   q=O['outer_permutation'];odd=O['transpose_each'];k=O['vertex_axis_permutation']
   if not all(np.array_equal(VV[a],ZZ[k[a]][np.ix_(q,q)])for a in range(3)):continue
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
    Df,rank=fmpq_mat(512,16,list(M.flat)).rref()
    if rank!=15:break
    piv=[next(j for j in range(16)if Df[i,j])for i in range(15)]
    n=next(j for j in range(16)if j not in piv)
    L=[Q(0)]*16;L[n]=Q(1)
    for i,j in enumerate(piv):L[j]=-Df[i,n]
    G=fmpq_mat(4,4,L);assert G.det()
    assert all(G*fmpq_mat(4,4,list(x.flat))==fmpq_mat(4,4,list(y.flat))*G for x,y in zip(X,Y))
    MM.append(list(map(str,L)))
   if len(MM)==3:
    o=dict(source_slopes=r,target_slopes=[1,1,1],absolute_vertex_permutation=k,transpose=odd,outer_permutation=q,exact_gauges=MM)
    print('MATCH',o,flush=True)
    Path('verify-D992-DPS48-exceptional-border-residual-orbit.json').write_text(json.dumps(o,indent=2)+'\n')
    return
 print('none',flush=True)
if __name__=='__main__':main()
