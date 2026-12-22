#!/usr/bin/env python3
"""Replay one exact self reflection; materialize both bivariate input fibres."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from sympy import Matrix
from itertools import product
from math import lcm
import hashlib,json
from verify_D823_DPS48_stochastic_rounding_variance import load
from replay_D881_surface_and_arithmetic import csum

def main():
 P=Path('scout-D882-DPS48-axis-reflection-14.json')
 H=Path('verify-D881-DPS48-fixed-U-rational-surface.json')
 R=json.loads(P.read_bytes());z=json.loads(H.read_bytes())
 J=R['term_permutation'];assert set(J)==set(range(48))
 s=R['orientation'];assert s==[1,0,2] and R['transpose_each']
 A=[Matrix(4,4,a) for a in R['physical_gauges']];B=[a.inv() for a in A]
 rat=[[Q(c)for c in t]for t in R['atom_factor_ratios']]
 T=[[Matrix(4,4,[Q(u)for u in t])for t in k]for k in load()]
 def act(i,j,M):return A[j]*M.T*B[(j+1)%3]/rat[i][j]
 for i,j in product(range(48),range(3)):
  assert rat[i][0]*rat[i][1]*rat[i][2]==1
  assert act(i,j,T[i][s[j]])==T[J[i]][j]
 ord1=[2,0,1]  # the cyclic order when V is last
 pol={};DM={tuple(k):int(c) for k,c in z['denominator']}
 for k,L in z['numerator']:
  X=[0]*1536
  for i,q in L:X[i]=q
  Y=[None]*48
  for i in range(48):
   V=Matrix(4,4,X[i*32:i*32+16]);W=Matrix(4,4,X[i*32+16:i*32+32])
   Y[J[i]]=list(act(i,2,W))+list(act(i,0,V))
  pol[tuple(k)]=[[Q(v)/4 for v in x]for x in Y]
 assert all(r==list(T[i][2])+list(T[i][0])for i,r in enumerate(pol[0,0]))
 vv=[[Q(x)for x in T[i][1]]for i in range(48)]
 va=lcm(*(x.denominator for m in vv for x in m))
 n1=lcm(*(x.denominator for M in pol.values() for r in M for x in r))
 Y=np.array([[int(v*va)for v in r]for r in vv],np.int64)
 N={k:np.array([[int(v*n1)for v in r]for r in M],np.int64)for k,M in pol.items()}
 D2=csum(DM,DM); E=np.zeros((16,16,16),np.int64)
 for i,j,k in product(range(4),repeat=3):
  E[4*k+i,4*i+j,4*j+k]=va*n1*n1
 b1=max(int(np.max(np.abs(X)))for X in N.values())
 b2=len(N)**2*48*b1*b1*int(np.max(np.abs(Y)))+max(map(abs,D2.values()))*va*n1*n1
 assert b2<2**62
 replay={}
 for (a,b),Z in N.items():
  for (c,d),X in N.items():
   t=(a+c,b+d)
   if t not in replay:replay[t]=np.zeros_like(E)
   replay[t]+=np.einsum('ti,tj,tk->ijk',Z[:,:16],X[:,16:],Y)
 for k in set(replay)|set(D2):
  assert np.array_equal(replay.get(k,np.zeros_like(E)),D2.get(k,0)*E)
 out=dict(status='exact_bivariate_reflection',source_U_sha256=hashlib.sha256(H.read_bytes()).hexdigest(),
   reflection_pin=P.name,reflection_sha256=hashlib.sha256(P.read_bytes()).hexdigest(),
   exact_base_factor_entries=2304,working_order=ord1,shape=[4,4,4],ordinary_products=48,
   fixed_leg_integer_scale=va,numerator_integer_scale=n1,
   denominator=z['denominator'],numerator=[(k,[(a,int(v))for a,v in enumerate(M.reshape(-1))if v])for k,M in N.items()],
   maximum_absolute_accumulator=b2,verified_scalar_coefficients=4096*len(set(replay)|set(D2)))
 txt=json.dumps(out,indent=2)+'\n';Path('verify-D883-DPS48-fixed-V-explicit-rational-surface.json').write_text(txt)
 print(hashlib.sha256(txt.encode()).hexdigest(),{k:v for k,v in out.items()if k not in ('numerator','denominator')})
if __name__=='__main__':main()
