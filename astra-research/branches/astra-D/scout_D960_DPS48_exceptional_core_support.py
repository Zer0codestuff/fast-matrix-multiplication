#!/usr/bin/env python3
"""Evaluate residual tensors over the newly classified exceptional exterior strata."""
from pathlib import Path
import numpy as np,json
from itertools import product
from flint import nmod_mat,nmod_poly,fmpq
from verify_D948_DPS48_explicit_palette_torus import model

p=1009
def F(q,p):
 q=fmpq(q);return int(q.numerator)*pow(int(q.denominator),-1,p)%p
def mm(A,p):return nmod_mat(*A.shape,A.reshape(-1).tolist(),p)
def main():
 E=json.loads(Path('verify-D956-DPS48-exterior-exceptional-divisor.json').read_bytes())['axes']
 P=model()
 def ev(A,x,y):return sum(F(q,p)*pow(x,i,p)*pow(y,j,p)for (i,j),q in A.to_dict().items())%p
 zero=[];special=[];ranks={}
 types=[('regular',-1,-1),('regular',2,3)]+[('exceptional',t,0)for t in range(-4,5)if t]
 for a in range(3):
  C=[]
  for key,x,y in types:
   if key=='regular':
    W=P[a][-1];V=[[[ev(u[i]*v[j],x,y)*pow(ev(d,x,y),-1,p)%p for i,j in product(range(4),repeat=2)]]for u,v,d in W]
   else:
    V=[]
    for q in E[a]['slot_limits']:
     d=pow(int(nmod_poly([F(w,p)for w in q['den']],p)(x)),-1,p)
     V.append([int(nmod_poly([F(w,p)for w in v],p)(x))*d%p for v in q['num']])
   C.append(np.stack([np.eye(4,dtype=np.int64),*np.array(V,np.int64).reshape(32,4,4)]))
  zero.append(C)
 for i,j,k in product(range(len(types)),repeat=3):
  if max(i,j,k)<2:continue
  U,V,W=zero[0][i].copy(),zero[1][j],zero[2][k]
  U[1:]*=-1
  K=np.einsum('hij,hkl,hmn->ilknmj',U,V,W).reshape(16,16,16)%p
  D=[mm(K.swapaxes(0,a).reshape(16,256).copy(),p).rank()for a in range(3)]
  r=tuple(D);ranks[r]=ranks.get(r,0)+1
  if min(r)<8:
   C=list(map(types.__getitem__,[i,j,k]));special.append(dict(charts=C,tucker=D));print(C,D,flush=True)
 O=dict(axes=types,residual_ranks=[(list(k),v)for k,v in sorted(ranks.items())],potential_support_drops=special)
 f=Path('scout-D960-DPS48-exceptional-core-support.json')
 f.write_text(json.dumps(O,indent=2)+'\n')
 print('ranks',ranks,flush=True)
if __name__=='__main__':main()
