#!/usr/bin/env python3
"""Try the six independent point/covector palettes, then inspect residual core support."""
import numpy as np
from itertools import product
from scout_D887_DPS48_splice_three_vertices import T,chart,chartW,combine,C,p
from audit_D876_LiWangHu_accurate_orbit_match import findmaps,read
from verify_D873_DPS48_full_tangent import mod
def ray(a):
 d=next(int(x)for x in a if x)
 return tuple(a*pow(d,-1,p)%p)
def pick(A,col):
 if col:return [np.array(ray(next(r for r in X.T if any(r))),np.int64)for X in A]
 return [np.array(ray(next(r for r in X if any(r))),np.int64)for X in A]
def main():
 _,B=read()
 G=findmaps(B[2],B[1],B[1],B[0])
 # Our audit palette frame acts mod 1009, as the modular tensor here.
 g,h,R=G[0]
 C0=[{tuple(v):i for i,v in enumerate(pick(T[:32,2],True))},
     {tuple(v):i for i,v in enumerate(pick(T[:32,1],False))}]
 refs0=pick(T[:32,1],True);refs1=pick(T[:32,0],False)
 Pi=[C0[0][ray(h@v%p)] for v in refs0]
 Qi=[C0[1][ray(v@g%p)] for v in refs1]
 def third(A):
  v=pick(A[:32,2],True);r=pick(A[:32,1],False)
  return [g@v[j]%p for j in Pi],[r[j]@h%p for j in Qi]
 def base(A,a):return pick(A[:32,a],True),pick(A[:32,(a-1)%3],False)
 I=np.einsum('ti,tj,tk->ijk',*T.reshape(48,3,16).transpose(1,0,2))%p
 for x,y,z in [((0,0),(0,0),(0,0)),((5,7),(9,17),(0,0)),((0,0),(0,0),(5,7)),((5,7),(9,17),(25,49)),((9,17),(5,7),(5,7))]:
  A0,A2,A1=[chart(C[b],*r)for r,b in zip([x,y,z],[1,0,0])]
  V=[base(A0,0),third(A1),base(A2,2)]
  H=np.zeros((32,3,4,4),np.int64)
  for i in range(32):
   for j in range(3):H[i,j]=np.outer(V[j][0][i],V[(j+1)%3][1][i])%p
   f=int(np.trace(H[i,0]@H[i,1]@H[i,2]))%p
   assert f;H[i,0]=H[i,0]*pow(f,-1,p)%p
  R=(I-np.einsum('ti,tj,tk->ijk',*H.reshape(32,3,16).transpose(1,0,2)))%p
  ranks=[mod(np.swapaxes(R,0,a).reshape(16,256),p).rank()for a in range(3)]
  print(x,y,z,'core ranks',ranks,flush=True)
if __name__=='__main__':main()
