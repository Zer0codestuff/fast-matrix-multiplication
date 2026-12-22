#!/usr/bin/env python3
"""Identify assignments whose arbitrary-ray rank lower is tight at seven."""
from pathlib import Path
from collections import Counter
import json
from hashlib import sha256
S=json.loads(Path('verify-D1128-DPS48-ten-sector-partition-final.json').read_text())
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
def select(P):
 N=len(P[0]);Q=1<<N
 G=[[rank([r[k]for k in range(N)if x>>k&1])for x in range(Q)]for r in P]
 dp=[G[0]]
 for j in range(1,4):
  new=[0]*Q
  for x in range(Q):
   c=x;y=N+1
   while True:
    y=min(y,dp[-1][x^c]+G[j][c])
    if not c:break
    c=(c-1)&x
   new[x]=y
  dp.append(new)
 def enumerate_best(j,X,old):
    if j==0:
        yield (X,)+old
        return
    c=X
    while True:
        if dp[j-1][X^c]+G[j][c]==dp[j][X]:
            yield from enumerate_best(j-1,X^c,(c,)+old)
        if not c:break
        c=(c-1)&X
 return dp[-1][-1],list(enumerate_best(3,Q-1,()))
D=[]
for d in S['rows']:
 K=d['K']
 X=[select([tuple(V[a][k][c]for k in K)for c in range(4)])for a in range(3)]
 assert all(s==7 for s,_ in X)
 D.append(dict(K=K,min_modes=[len(L)for _,L in X],assignments=[L for _,L in X]))
 print(K,D[-1]['min_modes'],flush=True)
text=json.dumps(D,separators=(',',':'))+'\n'
Path('scout-D1129-DPS48-ten-minimum-sector-profiles.json').write_text(text)
print(Counter(tuple(x['min_modes'])for x in D),sha256(text.encode()).hexdigest())
