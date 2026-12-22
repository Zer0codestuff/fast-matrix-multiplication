#!/usr/bin/env python3
"""Specialize both optimal rational mixing arcs at characteristic 2, without wrapping."""
from pathlib import Path
from fractions import Fraction
from itertools import product
from hashlib import sha256
import json
import numpy as np
from verify_D873_DPS48_full_tangent import mod
d0=Path('verify-D1173-DPS48-original-24-leaf-mixed-arc.json')
Y=json.loads(d0.read_bytes());assert Y['leg_integer_scales']==[1,1,1]
V0=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
D=json.loads(V0.read_bytes())
X=np.array(D['term_factors'],np.int64).transpose(1,0,2)%2
P=np.zeros((4,3,336,64),np.int64);P[0]=X;P[1,:2]=X[:2];P[2,:2]=X[:2]
P[:,:,Y['changed_products'],:]=np.array(Y['changed_abc_samples'],np.int64).transpose(1,2,0,3)%2
X0=np.loadtxt('D1048-planes.in',np.int64).reshape(3,48,4,64)
M=[]
for h,a in product(Y['changed_leaf_support'],range(2)):
   L=np.vstack([X0[a,h],(P[1,a,7*h:7*h+7,:]+P[0,a,7*h:7*h+7,:])%2])
   k=mod(L%2,2).rank()
   if k>4:M.append((h,a,k))
assert len(set(h for h,a,k in M))==24
print('nonsplit mod2 24-leaf moves',len(M),flush=True)
d1=Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json')
Z=json.loads(d1.read_bytes())
def pn(T):
    x=Fraction(T)
    assert x.denominator%2
    return x.numerator&1
def rho(r,s):
    t=list(map(Fraction,r))
    return pn(t[0]*2**s)|(pn(t[1]*2**s)<<1)
def mm(a,b):
 u,v=a&1,a>>1;c,d=b&1,b>>1
 return ((u*c)^(v*d))|(((u*d)^(v*c)^(v*d))<<1)
C0=[]
for sx,v in enumerate(Z['factors']):
   d=[rho(x,i)for i,x in enumerate(v['den'])]
   N=[[rho(x,i)for i,x in enumerate(r)]for r in v['num']]
   assert d[0]==1
   assert any(s[0]for s in N)
   r=next(i for i,s in enumerate(N)if s[0])
   o=[i for i,s in enumerate(N)if mm(N[r][0],s[1]if len(s)>1 else 0)!=mm(s[0],N[r][1]if len(N[r])>1 else 0)]
   if o:C0.append((Z['W'][sx//3],sx%3,r,o[0]))
print('split F4 first-order moves',C0,flush=True)
Z0=dict(nonsplit_arc=sha256(d0.read_bytes()).hexdigest(),split_arc=sha256(d1.read_bytes()).hexdigest(),
   actual_nonsplit_mod2_plane_moves=M,split_after_scaling_y_equals_2u_moves=C0)
s=json.dumps(Z0,indent=2)+'\n';Path('scout-D1181-DPS48-base-characteristic-two-optimal-arcs.json').write_text(s)
print(sha256(s.encode()).hexdigest())
