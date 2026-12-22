"""Standard-library direct Brent and binary-circuit replay for the doubled tensor."""
from itertools import product
from pathlib import Path
from math import prod
from hashlib import sha256
import json
p=Path(__file__).parent
raw=(p/'verify_F450_double_M4_integer48.json').read_bytes()
D=json.loads(raw)
X=list(product(range(16),repeat=3))
T={(4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3)}
Y=[]
for q in D:
 A=q['two_M4_48_integer_atoms'];assert len(A)==48 and all(len(s)==3 and all(len(a)==16 for a in s)for s in A)
 assert all(type(v) is int for s in A for a in s for v in a)
 C=[[prod(s[a][x[a]]for a in range(3))for x in X]for s in A]
 assert all(sum(u)==2*int(x in T)for u,x in zip(zip(*C),X))
 R=[sum((v%2)<<i for i,v in enumerate(u))for u in C]
 assert len(set(R))==48 and all(R)
 P={};N=[]
 for i,z in enumerate(R):
  w=1<<i
  while z:
   k=z.bit_length()-1
   if k not in P:P[k]=(z,w);break
   x,y=P[k];z^=x;w^=y
  if not z:N.append(w)
 assert len(P)==47 and N==[(1<<48)-1]
 Y.append(dict(t=q['t'],native_coefficients=4096,slot_count=48,binary_heads=48,span_rank=47,sole_dependence='all 48'))
 print(q['t'], 'exact 2*MM4; all 48 primitive heads one binary circuit')
(p/'verify_F450_doubled_direct.json').write_text(json.dumps(dict(input_sha=sha256(raw).hexdigest(),results=Y),indent=2)+'\n')
