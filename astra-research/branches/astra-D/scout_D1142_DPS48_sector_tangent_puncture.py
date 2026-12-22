#!/usr/bin/env python3
"""Read the exact F4 tangent-code basis and check injective puncturings."""
from pathlib import Path
import json
from hashlib import sha256
from random import Random
from collections import Counter
MASK=(1<<92)-1
def tw(x):
 return ((x&0x55555555555555555555555555555555)<<1)^((x&0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)>>1)^(x&0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
def rank(W):
 B={}
 for q in W:
    while q:
        i=((q&-q).bit_length()-1)//2;a=q>>(2*i)&3
        t=B.get(i)
        if t:q^=t[a-1]
        else:
            d=tw(q);e=q^d
            B[i]=(q,d,e) if a==1 else (e,q,d) if a==2 else (d,e,q)
            break
 return len(B)
def trace_constraints(K,h):
 a=[[int(q>>(92*h+2*j)&3)for q in K]for j in range(46)]
 return [sum(x<<(2*j)for j,x in enumerate(z))for z in a]
D=[]
with Path('D1138-sector-tangent-kernels.out').open() as f:
 for k in range(64):
  i,r,n=map(int,f.readline().split());assert i==k and r+n==48*46
  K=[sum(q<<(64*j)for j,q in enumerate(map(int,f.readline().split())))for _ in range(n)]
  C=[trace_constraints(K,h)for h in range(48)]
  def cut(L):
      return rank(q for i in L for q in C[i])
  assert cut(range(48))==n
  H=[
     list(range(32)),list(range(32,48)),list(range(0,16)),list(range(16,32)),
     [i for i in range(48)if i%2==0],[i for i in range(48)if i%2],
     [i for i in range(48)if i%3==0],[i for i in range(48)if i%3==1],[i for i in range(48)if i%3==2],
     [i for i in range(48)if i<8 or 16<=i<24 or 32<=i<40],
     [i for i in range(48)if 8<=i<16 or 24<=i<32 or 40<=i<48],
  ]
  d=dict(i=i,r=r,n=n,checks=[cut(h)for h in H],leaf_ranks=[cut([h])for h in range(48)])
  D.append(d)
  if n:print(i,n,d['checks'],Counter(d['leaf_ranks']),flush=True)
 assert not f.readline()
p=Path('scout-D1142-DPS48-sector-tangent-puncture.json')
s=json.dumps(dict(L=H,rows=D),separators=(',',':'))+'\n';p.write_text(s)
print(sha256(s.encode()).hexdigest())
