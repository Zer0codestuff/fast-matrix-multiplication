#!/usr/bin/env python3
"""Independent exact proof of the compact ordinary 4-square embedding."""
from pathlib import Path
import json,itertools
P=Path(__file__).parent
D=json.loads((P/'zero_packet_27_embed_small_mm_result.json').read_text())
n=D['n']; assert n==4; m=n*n
L=D['axes'];Phi=set(tuple(L[j][x] for j,x in enumerate(z)) for z in D['phi_positions'])
M=[(1<<(n*i+j),1<<(n*j+k),1<<(n*k+i)) for i,j,k in itertools.product(range(n),repeat=3)]
Z=D['terms'];T=[*M,*Z];assert len(T)==91
def bit(x,i):return (x>>i)&1
def value(t,u):return all(bit(x,i) for x,i in zip(t,u))
carry=0;bad=0;coefs=0
for a,b,c in itertools.product(range(m),repeat=3):
 expect=int(a%n==b//n and b%n==c//n and c%n==a//n)
 got=sum(value(t,(a,b,c)) for t in T)
 assert got%2==expect
 coefs+=1
 if (a,b,c) in Phi:carry+=(got-expect)//2
assert carry%2
der=0
for t0 in T:
 for j in range(3):
  for i in range(m):
   t=list(t0);t[j]=1<<i
   assert not sum(value(t,u) for u in Phi)%2
   der+=1
out=dict(shape=[4,4,4],products=len(T),literal_target_coefficients=coefs,derivative_pairings=der,carry=carry)
print(json.dumps(out,sort_keys=True))
(P/'zero_packet_27_embed_small_mm_check_result.json').write_text(json.dumps(out,indent=2)+'\n')
