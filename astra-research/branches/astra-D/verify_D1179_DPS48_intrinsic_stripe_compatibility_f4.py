#!/usr/bin/env python3
"""Actual D1046 strain kills all core-supported F4 tangent-code words."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
import numpy as np
p=Path('verify_D1121_DPS48_exact_sector_pair_rigidity.py')
exec(p.read_text().split('Ws=[]')[0])
p0_native=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
D=json.loads(p0_native.read_text());assert D['denominator']==1
U=np.array(D['term_factors'],np.int64).reshape(48,7,3,4,2,4,2).transpose(0,1,2,3,5,4,6).reshape(48,7,3,16,2,2)%2
V0=[int(x)for x in Path('D1121-exact-lift-sector-ray-mod4.in').read_text().split()]
V0=np.array(V0,np.int64).reshape(3,48,4)
EV=(1<<5000)//3
def tw(x):x=int(x);return ((x&EV)<<1)^((x&~EV)>>1)^(x&~EV)
def pk(L):return sum(int(q)<<(2*i)for i,q in enumerate(L))
def uq(x,i):return x>>(2*i)&3
def prod(a,b):return ((b if a&1 else 0)^(tw(b) if a&2 else 0))
def dot(a,b):
 x=0
 while a and b:
  p=((b&-b).bit_length()-1)//2
  x^=prod(uq(a,p),uq(b,p))
  b&=~(3<<(2*p))
 return x
def echel(rows):
 B={}
 for q in rows:
    while q:
        i=((q&-q).bit_length()-1)//2
        a=uq(q,i)
        if i in B:q^=prod(a,B[i])
        else:B[i]=prod((0,1,3,2)[a],q);break
 return B
def kernel(rows,n):
 B=sorted(echel(rows).items(),reverse=True)
 P={j for j,_ in B}
 out=[]
 for k in range(n):
    if k in P:continue
    q=1<<(2*k)
    for j,r in B:q|=dot(r,q)<<(2*j)
    out.append(q)
 return out
Cs=np.zeros((48,7,3,4),np.int64)
W=list(range(32,48))
for h,a in product(W,range(3)):
    l,r=(list(map(list,zip(*S))),list(map(list,zip(*A)))) if a<2 else (A,S)
    for t in range(7):
      T=[mm(mm(l,[[(int(z),0)for z in row]for row in M]),r)for M in U[h,t,a]]
      for s in range(4):
        ray=int(V0[a,h,s]);j=((ray&-ray).bit_length()-1)//2
        y=[pn(M[s//2][s%2])for M in T]
        c=prod(y[j],(0,1,3,2)[uq(ray,j)])
        assert prod(c,ray)==pk(y)
        Cs[h,t,a,s]=c
R=[];sector_ids=[]; nn=[]
f=Path('D1138-sector-tangent-kernels.out')
with f.open()as fp:
 for s in range(64):
    x,r,n=map(int,fp.readline().split());assert x==s and r+n==2208
    K=[sum(q<<(64*j)for j,q in enumerate(map(int,fp.readline().split())))for _ in range(n)]
    Q=kernel((pk(uq(z,j)for z in K)for j in range(32*46)),n)
    for k in Q:
      m=0
      for j,z in enumerate(K):m^=prod(uq(k,j),z)
      assert not m&((1<<(32*92))-1)
      assert m
      R.append(m);sector_ids.append((s//16,s//4%4,s%4))
    nn.append(len(Q))
assert len(R)==64 and nn.count(4)==16 and nn.count(0)==48
weights={}
for h in W:
    for x,y,z in product(range(4),repeat=3):
       c=0
       for t in range(7):c^=prod(prod(Cs[h,t,0,x],Cs[h,t,1,y]),Cs[h,t,2,z])
       matched=(x//2==z//2 and y%2==z%2 and x%2==y//2)
       assert bool(c)==matched,(h,x,y,z,c)
       if matched:weights[h,x//2,x%2,y%2]=c
assert len(weights)==16*8
assert all(x//2==z//2 and y%2==z%2 for x,y,z in sector_ids)
rows=[];idx=[]
for h,a in product(W,range(2)):
 qx=[b for b in range(3)if b!=a]
 for s in range(4):
   R0=[]
   for y0 in range(2):
      v=[0]*16
      for t0 in range(2):
         if a==0:
            x,z=s//2,t0
            v[4*(2*y0+z)+(2*x+z)]=weights[h,x,y0,z]
         else:
            x,z=t0,s%2
            v[4*(2*x+y0)+(2*x+z)]=weights[h,x,y0,z]
      R0.append(pk(v))
   Ann=kernel(R0,16);assert len(Ann)==14
   ray=int(V0[a,h,s])
   key=((ray&-ray).bit_length()-1)//2
   mulinv=(0,1,3,2)[uq(ray,key)]
   for j,w in product(range(16),Ann):
      row=[]
      for ids,z in zip(sector_ids,R):
         out=0
         if ids[a]==s:
            loc=46*h
            p0=16
            for b in range(3):
              x0=int(V0[b,h,ids[b]])
              k0=((x0&-x0).bit_length()-1)//2
              if a==b:
                f0=(z>>(2*loc))&((1<<(2*p0))-1)
                if b:
                   u=f0&((1<<(2*k0))-1);v=f0^(u)
                   f0=u|(v<<2)
                q=uq(f0,j)^prod(prod(uq(f0,key),mulinv),uq(ray,j))
                e=4*ids[qx[0]]+ids[qx[1]]
                out=prod(q,uq(w,e))
                break
              loc+=p0
              p0=15
         row.append(out)
      rows.append(pk(row));idx.append((h,a,s,j,w))
rank=len(echel(rows));print('core intrinsic stripe compatibility rank',rank,len(R),flush=True);assert rank==64
O=dict(kernel_source_sha=sha256(f.read_bytes()).hexdigest(),native_source_sha=sha256(p0_native.read_bytes()).hexdigest(),
       core=W,matched_weights=len(weights),code_nullities=nn,constraint_rank=rank,relation_count=len(R),rows=len(rows))
s=json.dumps(O,indent=2)+'\n';Path('verify-D1179-DPS48-intrinsic-stripe-compatibility-F4.json').write_text(s)
print(sha256(s.encode()).hexdigest())
