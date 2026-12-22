#!/usr/bin/env python3
"""Exact histogram of the DPS48/RandABC eighth-power cascade at one output coordinate."""
from collections import Counter, defaultdict
from itertools import permutations, product
from fractions import Fraction
from pathlib import Path
import json
import numpy as np
from verify_D823_DPS48_stochastic_rounding_variance import load, sms

A=(0,1,0,1,0,-1,0,-1,0,0,0,0,0,0,0,0)
B=(0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0)
S4=list(permutations(range(4)))
G=list((p,(1,)+s)for p in S4 for s in product((1,-1),repeat=3))

def pair_dot(f,ls,rs):
 p,s=ls; q,t=rs
 return [sum(w*s[i]*t[j]*u[4*p[i]+q[j]] for i,j,w in f)for u in pair_dot.table]

def run():
 T=load(); U=[[int(x)for x in t[0]]for t in T]; V=[[int(4*x)for x in t[1]]for t in T]; W=[[int(4*x)for x in p]for p in sms(Path('d801-dps-public-4x4x4-accurate_P.sms'))]
 assert all(U[j][i]==T[j][0][i] and V[j][i]==4*T[j][1][i] for j,i in product(range(48),range(16)))
 assert all(W[4*p+q][j]==4*T[j][2][4*q+p]for p,q,j in product(range(4),range(4),range(48)))
 aa=[(i,j,A[4*i+j])for i,j in product(range(4),repeat=2)if A[4*i+j]];bb=[(i,j,B[4*i+j])for i,j in product(range(4),repeat=2)if B[4*i+j]]
 norm2=sum(a*a for a in A)*sum(b*b for b in B);assert norm2==8
 z=Counter();top_orientation_count=0;top_multiplicity=0
 id0=np.array([p[0]for p,s in G],np.int64);WW=np.array(W,np.int64).reshape(4,4,48)[id0[:,None],id0[None,:],:]
 for S in G:
  U0=[[Counter()for q in range(48)]for p in range(4)]; V0=[[Counter()for q in range(48)]for p in range(4)]
  pair_dot.table=U; ff=[];gg=[]
  for R in G:
   Z=pair_dot(aa,R,S);ff.append(Z)
   for T0,d in zip(U0[R[0][0]],Z):T0[abs(d)]+=1
  pair_dot.table=V
  for R in G:
   Z=pair_dot(bb,S,R);gg.append(Z)
   for T0,d in zip(V0[R[0][0]],Z):T0[abs(d)]+=1
  A0=np.array(ff,dtype=np.int64);B0=np.array(gg,dtype=np.int64)
  assert np.max(abs(A0))<=8 and np.max(abs(B0))<=8
  counts=np.sum(abs(A0[:,None,:]*B0[None,:,:]*WW)==128,axis=2)
  top_orientation_count+=int(np.sum(counts>0)); top_multiplicity=max(top_multiplicity,int(counts.max()))
  for p,q in product(range(4),repeat=2):
   for a,b,w in zip(U0[p],V0[q],W[4*p+q]):
    if w:
     for u,n in a.items():
      for v,m in b.items():z[abs(w)*u*v]+=n*m
 # G is the signed-permutation group divided by a global sign. The absolute
 # moment and original marked-output coordinate are unaffected by such a sign.
 normalizer=len(G)**3
 mom={str(k):str(Fraction(sum(j**k*v for j,v in z.items()),normalizer*16**k*norm2**(k//2)))for k in (2,4,6,8,10,12)}
 assert Fraction(mom['8'])>Fraction(13,10)
 assert top_orientation_count==2048 and z[128]==top_orientation_count and top_multiplicity==1
 assert Fraction(top_orientation_count,len(G)**3)*8**4==Fraction(32,27)
 out=dict(a=A,b=B,marked_output=[0,0],normalizing_input_norm_squared_product=norm2,orientations=normalizer,
          histogram_of_scaled_absolute_child_multiplier=dict(sorted(z.items())),powers=mom,
          top_mass=str(Fraction(z[max(z)],normalizer)),max_scaled_multiplier=max(z),
          top_orientation_count=top_orientation_count,top_multiplicity_per_orientation=top_multiplicity,
          top_eighth_moment_gain=str(Fraction(top_orientation_count,normalizer)*8**4),
          exact_mean_square_input_and_output_units=16)
 print(json.dumps(out),flush=True);Path('verify-D832-eighth-moment-branching.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
