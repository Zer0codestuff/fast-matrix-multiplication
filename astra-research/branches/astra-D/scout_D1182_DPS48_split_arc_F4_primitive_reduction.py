#!/usr/bin/env python3
"""Try primitive 2-adic specialization of the explicit split 12-product Laurent arc."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
p=Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json')
Y=json.loads(p.read_bytes())
def v(x):
 if not x:return 10000
 a,b=abs(x.numerator),x.denominator
 return (a&-a).bit_length()-(b&-b).bit_length()
def red(x):
 assert x.denominator%2
 return x.numerator&1
def cv(T,scale=0):
 a,b=(Q(x)*Q(2)**scale for x in T)
 return red(a)|(red(b)<<1)
def mm(a,b):
 u,v=a&1,a>>1;c,d=b&1,b>>1
 return ((u*c)^(v*d))|(((u*d)^(v*c)^(v*d))<<1)
def ord0(A):return next(i for i,z in enumerate(A)if z)
def primo(S):
 return min(v(Q(q))for x in S for q in x)
def ref(A):
 j=next(j for j,x in enumerate(A)if x)
 return [mm(x,(0,1,3,2)[A[j]])for x in A]
D=[]
for h,label in enumerate(Y['W']):
  vsum=0;ysum=0;M=[]
  for a in range(3):
    f=Y['factors'][3*h+a]
    vals=primo(sum(f['num'],[])),primo(f['den'])
    vd=[cv(z,-vals[1])for z in f['den']]
    vn=[[cv(z,-vals[0])for z in row]for row in f['num']]
    on=min(ord0(z)for z in vn if any(z))
    od=ord0(vd)
    vsum+=vals[0]-vals[1];ysum+=on-od
    coef=lambda i,j: vn[i][j]if j<len(vn[i])else 0
    z0=[coef(i,on)for i in range(16)]
    r0=[cv(row[0])for row in f['num']]
    j=next(i for i,z in enumerate(z0)if z)
    moved=any(mm(z0[i],coef(j,s))!=mm(coef(i,s),z0[j])for i in range(16)for s in range(max(map(len,vn))))
    M.append(dict(a=a,coeff_2adic_min=vals,y_order=on-od,init_ray_original=ref(z0)==ref(r0),moves=moved))
  print(label,'2-adic',vsum,'y-order',ysum,[m['init_ray_original']for m in M],[m['moves']for m in M],flush=True)
  D.append(dict(h=label,whole_2adic_order=vsum,whole_y_order=ysum,factors=M))
s=json.dumps(D,indent=2)+'\n';Path('scout-D1182-DPS48-split-arc-F4-primitive-reduction.json').write_text(s)
print(sha256(s.encode()).hexdigest())
