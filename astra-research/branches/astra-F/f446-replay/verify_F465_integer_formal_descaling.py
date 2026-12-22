"""Standard-library descaling certificate from the proved F456 rational identity."""
from fractions import Fraction as Q
import json
from pathlib import Path
from math import gcd,lcm
from itertools import product
from collections import Counter
from hashlib import sha256
p=Path(__file__).parent
def read(n,h):
 raw=n.read_bytes();assert sha256(raw).hexdigest()==h
 return json.loads(raw)
A=read(p.parent/'f441-replay'/'verify_F448_multi_symbolic_d6.json','23c873296c649a15293e058e2a2542bb103464f183724934db9ab5141dcaae80')['s']
R=read(p.parent.parent/'astra-D'/'verify-D961-DPS48-universal-binary-residual.json','4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d')
Z={i for i,v in R['full_integral_nonzero_residual']if v%2}
OR=(0,)*6
C=Counter();K=[]
for s in A:
 A0=[]
 for leg in s:
  B0=[]
  for frac in leg:
   M=[{tuple(k):Q(v,1<<sum(k))for k,v in a}for a in frac]
   L=lcm(*(q.denominator for d in M for q in d.values()))
   g=gcd(*(int(q*L)for d in M for q in d.values()));assert g
   D=[{k:int(q*L/g)for k,q in d.items()}for d in M]
   v=D[1].get(OR,0);assert abs(v)==1
   C[v]+=1
   B0.append(D)
  A0.append(B0)
 K.append(A0)
H=[[[n.get(OR,0)%2 for n,d in a]for a in s]for s in K]
for h,u in enumerate(product(range(16),repeat=3)):
 assert sum(s[0][u[0]]*s[1][u[1]]*s[2][u[2]]for s in H)%2==int(h in Z)
E=[[[[[(k,v)for k,v in poly.items()]for poly in q]for q in leg]for leg in s]for s in K]
(p/'verify_F465_integer_formal_descaling.json').write_text(json.dumps(dict(s=E,denominator_constants=C,literal_binary_origin_checked=4096,variables=['t0','t1','t2','z1','z0','z2']),separators=(',',':'))+'\n')
print('all 816 denominator constants ±1:', C, '; literal binary origin verified')
