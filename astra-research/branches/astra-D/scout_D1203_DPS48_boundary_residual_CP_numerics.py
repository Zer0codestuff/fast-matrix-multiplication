#!/usr/bin/env python3
"""Exploratory CP scout at the literal D887 compactified residual, not an exact result."""
from pathlib import Path
from fractions import Fraction
import gzip,json
import numpy as np
from hashlib import sha256
from time import time
import sys
p=Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz')
Q=json.loads(gzip.decompress(p.read_bytes()))
D=json.loads(Path('scout-D1201-DPS48-boundary-residual-slice-algebra.json').read_text())
case=int(sys.argv[1])if len(sys.argv)>1 else 0
rank=int(sys.argv[2])if len(sys.argv)>2 else 15
cx='--complex'in sys.argv
U=Q[case];J=D[case]['coordinate_chart']
T=np.array([[[float(Fraction(t))for t in row]for row in mat]for mat in U['residual']],float)[np.ix_(*J)]
# Orthonormalize the exact coordinate compression for numerical conditioning.
for a in range(3):
 M=np.moveaxis(T,a,0).reshape(8,64)
 W,s,_=np.linalg.svd(M,full_matrices=False)
 F=np.diag(np.maximum(s,1e-14)**(-1/3))@W.T
 T=np.moveaxis((F@M).reshape(8,8,8),0,a)
T/=np.linalg.norm(T)
def solve(T,rank,seed,cx):
 g=np.random.default_rng(seed)
 U=[g.standard_normal((8,rank))for _ in range(3)]
 if cx:U=[u+1j*g.standard_normal((8,rank))for u in U]
 T0=[np.moveaxis(T,a,0).reshape(8,64).T for a in range(3)]
 best=1e15;best_W=None
 for i in range(2400):
  for a in range(3):
    K=[u for b,u in enumerate(U)if a!=b]
    X=(K[0][:,None,:]*K[1][None,:,:]).reshape(64,rank)
    U[a]=np.linalg.lstsq(X,T0[a],rcond=1e-12)[0].T
  C=np.array([np.linalg.norm(U[a],axis=0)for a in range(3)])
  gscale=np.exp(np.sum(np.log(np.maximum(C,1e-28)),axis=0)/3)
  for a in range(3):U[a]*=(gscale/np.maximum(C[a],1e-28))
  if i%10==0 or i==2399:
    E=np.linalg.norm(T-np.einsum('ir,jr,kr->ijk',*U))
    if E<best:best=E;best_W=[u.copy()for u in U]
    if E<1e-9:break
 return float(best),best_W,i
out=[]
for k in range(16):
 t=time();e,L,i=solve(T,rank,120401+case*101+k,cx)
 print(case,rank,cx,k,e,max(np.linalg.norm(x,axis=0).max()for x in L),i,round(time()-t,2),flush=True)
 out.append([k,e,int(i)])
 if e<1e-9:np.savez(f'scout-D1203-case{case}-r{rank}-numerical-alt-{k}.npz',*L);break
d=dict(case=case,complex=cx,rank=rank,target=sha256(p.read_bytes()).hexdigest(),values=out)
s=json.dumps(d,separators=(',',':'))+'\n';p=Path(f'scout-D1203-case{case}-r{rank}-cx{int(cx)}-numerics.json');p.write_text(s)
print(sha256(s.encode()).hexdigest(),flush=True)
