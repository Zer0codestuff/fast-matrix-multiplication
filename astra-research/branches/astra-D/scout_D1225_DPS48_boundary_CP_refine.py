#!/usr/bin/env python3
"""Exploratory complex Gauss-Newton on boundary residual, not an exact result."""
from pathlib import Path
src=Path('scout_D1203_DPS48_boundary_residual_CP_numerics.py').read_text()
exec(src[:src.index(chr(10)+'out=[]')])
from scipy.linalg import lstsq
case=int(sys.argv[1]);rank=int(sys.argv[2]);seed=int(sys.argv[3])
n=8
e,U,it=solve(T,rank,120401+case*101+seed,True)
print('ALS',case,rank,seed,e,flush=True)
B=[]
for a in [1,2]:
 J=np.argmax(np.abs(U[a]),axis=0);p=U[a][J,np.arange(rank)].copy()
 assert min(np.abs(p))>1.e-10
 U[a]/=p;U[0]*=p;B.append(J)
g=[np.ones((8,rank),bool)for _ in range(3)]
for a,J in enumerate(B,1):g[a][J,np.arange(rank)]=False
F=lambda V:np.einsum('ir,jr,kr->ijk',*V).reshape(512)-T.ravel()
inds=[np.nonzero(x)for x in g]
Jall=[]
for a,Idx in enumerate(inds):
  B0=np.zeros((8,8,8,len(Idx[0])),np.complex128)
  for j,i in enumerate(Idx[0]):
    k=[slice(None)]*4;k[a]=i;k[-1]=j
    B0[tuple(k)]=1
  Jall.append(B0)
z=1.
for i in range(700):
 R=F(U);old=np.linalg.norm(R)
 if i%10==0 or old<1.e-9:print(i,old,max(np.max(np.abs(u))for u in U),z,flush=True)
 if old<1.e-10:break
 J=[]
 for a in range(3):
    K=[i0 for i0 in range(3)if a!=i0]
    V=Jall[a].copy()
    for c in K:
       sh=[1]*4;sh[c]=8;sh[-1]=V.shape[-1]
       V*=U[c][:,inds[a][1]].reshape(sh)
    J.append(V.reshape(512,-1))
 K=np.concatenate(J,axis=1)
 dk,err,r0,s0=lstsq(K,-R,cond=1e-10,lapack_driver='gelsy')
 step=[np.zeros_like(u)for u in U];j=0
 for a in range(3):
   n=int(g[a].sum());step[a][g[a]]=dk[j:j+n];j+=n
 z=min(z*2,1.0);ok=False
 while z>1e-12:
   U1=[u+z*k for u,k in zip(U,step)]
   val=np.linalg.norm(F(U1))
   if val<old:U=U1;ok=True;break
   z*=.5
 if not ok:break
f=f'scout-D1225-case{case}-r{rank}-seed{seed}-complex.npz'
np.savez(f,T,*U)
print('end',i,np.linalg.norm(F(U)),sha256(Path(f).read_bytes()).hexdigest())
