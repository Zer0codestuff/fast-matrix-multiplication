#!/usr/bin/env python3
"""Compute minimum dimension of arbitrary one-ray choices across four sectors."""
from pathlib import Path
from collections import Counter
import json
from hashlib import sha256
S=json.loads(Path('verify-D1127-DPS48-ten-packet-exceptions.json').read_text())
V=[list(map(int,l.split()))for l in Path('D1121-exact-lift-sector-ray-mod4.in').read_text().splitlines()]
V=[V[48*i:48*(i+1)]for i in range(3)]
def tw(x):return ((x&0x55555555)<<1)^((x&0xaaaaaaaa)>>1)^(x&0xaaaaaaaa)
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
def min_partition(P):
 N=len(P[0]);Q=1<<N
 G=[[rank([r[k]for k in range(N)if x>>k&1])for x in range(Q)]for r in P]
 dp=G[0]
 for j in range(1,4):
  new=[0]*Q
  for x in range(Q):
   c=x;y=N+1
   while True:
    y=min(y,dp[x^c]+G[j][c])
    if not c:break
    c=(c-1)&x
   new[x]=y
  dp=new
 return dp[-1],[r[-1]for r in G]
out=[]
for d in S['rows']:
 if d['sum']>=22:continue
 K=[i for i in range(48)if d['mask']>>i&1]
 M=[min_partition([tuple(V[a][k][c]for k in K)for c in range(4)])for a in range(3)]
 print(K,M,flush=True)
 out.append(dict(K=K,min_mod4_sector_partition_ranks=M,sum=sum(r for r,S in M)))
H=Counter(q['sum']for q in out)
p=Path('verify-D1128-DPS48-ten-sector-partition-final.json')
text=json.dumps(dict(rows=out,histogram=H),separators=(',',':'))+'\n';p.write_text(text)
print(H,sha256(text.encode()).hexdigest())
