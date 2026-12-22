#!/usr/bin/env python3
"""Howell-Lafon and our rational hyperplane restriction: exact Jacobian controls."""
from fractions import Fraction as Q
import contextlib, io, json
with contextlib.redirect_stdout(io.StringIO()):
 from fmm_C1075_real_quaternion_restricted_seven import qm,e,BC
 from fmm_C1074_real_quaternion_projected_rank6 import solve

def jac(D,shape):
 def prod(a,b,c):return [x*y*z for x in a for y in b for z in c]
 J=[]
 for a,b,c in D:
  J.extend(prod(e(shape[0],j),b,c) for j in range(shape[0]))
  J.extend(prod(a,e(shape[1],j),c) for j in range(shape[1]))
  J.extend(prod(a,b,e(shape[2],j)) for j in range(shape[2]))
 _,piv=solve(J,[0]*len(J[0]));det=None
 if len(piv)==len(J[0]):
  M=[[Q(x) for x in r] for r in zip(*(J[i] for i in piv))];det=Q(1)
  for j in range(len(M)):
   k=next(k for k in range(j,len(M)) if M[k][j])
   if k!=j:M[j],M[k]=M[k],M[j];det=-det
   d=M[j][j];det*=d
   for k in range(j+1,len(M)):
    c=M[k][j]/d;M[k]=[x-c*z for x,z in zip(M[k],M[j])]
 return {'shape':[len(J[0]),len(J)],'rank':len(piv),'minor_columns':piv,'det':str(det)}

H=[
((1,1,0,0),(1,1,0,0),(0,2,0,0)),
((0,0,-1,1),(0,0,1,-1),(2,0,0,0)),
((-1,1,0,0),(0,0,1,1),(0,0,-2,0)),
((0,0,1,1),(-1,1,0,0),(0,0,0,-2)),
((0,1,0,1),(0,1,1,0),(-1,-1,1,1)),
((0,1,0,-1),(0,1,-1,0),(-1,-1,-1,-1)),
((1,0,1,0),(1,0,0,-1),(1,-1,1,-1)),
((1,0,-1,0),(1,0,0,1),(1,-1,-1,1))]
H=[(a,b,tuple(Q(x,2) for x in c)) for a,b,c in H]
for i in range(4):
 for j in range(4):
  assert [sum(a[i]*b[j]*c[k] for a,b,c in H) for k in range(4)]==qm(e(4,i),e(4,j)),(i,j)
answer={'Hamilton':jac(H,(4,4,4)),'Hamilton_Brent':64,'restricted':jac(BC,(4,3,4)),'restricted_Brent':48}

# Perturb the first short coefficient of the first Howell product by h.
# An endpoint witness at h=1 proves the minor is a nonzero polynomial.
import random
P=[[list(v) for v in x]for x in H];P[0][0][0]+=1
reg=jac(P,(4,4,4))
assert reg['rank']==64 and reg['det']=='108'
# A generic rank-seven real submersion proves positive-volume rank seven,
# while the rank-at-most-six parameter dimension is 60<64.
rng=random.Random(1076)
for tries in range(1,151):
 G=[[[rng.randint(-1,1) for i in range(4)]for j in range(3)] for k in range(7)]
 witness=jac(G,(4,4,4))
 if witness['rank']==64:
  break
assert witness['rank']==64
answer.update({'Hamilton_first_coefficient_perturbed_at_1':reg,'generic_seven_terms':G,'generic_seven_jacobian':witness,'tries':tries})
print(json.dumps(answer,indent=2))
