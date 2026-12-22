"""Pure exact standard-library verification of the F429 integer witness."""
from pathlib import Path
from itertools import product
from fractions import Fraction
from hashlib import sha256
from math import gcd
from collections import Counter
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
def readpin(name,pin):
 raw=(P/name).read_bytes()
 assert sha256(raw).hexdigest()==pin
 return json.loads(raw)
D=readpin('verify-D961-DPS48-universal-binary-residual.json','4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d')
G=readpin('verify-D956-DPS48-exterior-exceptional-divisor.json','8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458')
L=json.loads((p.parent/'f428-replay/scout_F428_rank17_padic_reconstruct.json').read_text())[1]['ambient_slots']
L=[tuple(tuple(int(v)for v in leg)for leg in s)for s in L]
def egcd(a,b):
 if not b:return(abs(a),1 if a>=0 else -1,0)
 g,x,y=egcd(b,a%b);return(g,y,x-(a//b)*y)
def rank1_factor(P):
 i,j=next((i,j)for i,j in product(range(4),repeat=2)if P[4*i+j])
 col=[P[4*i+j]for i in range(4)]
 g=gcd(*col)
 u=[x//g for x in col]
 z=[0]*4;b=0
 for i,v in enumerate(u):
  c,alpha,beta=egcd(b,v)
  z=[t*alpha for t in z];z[i]+=beta;b=c
 assert sum(i*j for i,j in zip(z,u))==1
 v=[sum(z[i]*P[4*i+j]for i in range(4))for j in range(4)]
 assert P==[a*b for a,b in product(u,v)]
 return (u,v)
def make_proj(I):
 P=[]
 for row in I['slot_limits']:
  q=sum(map(Fraction,row['den']))
  W=[sum(map(Fraction,c))/q for c in row['num']]
  assert len(W)==16 and all(x.denominator==1 for x in W) and sum(W[5*j]for j in range(4))==1
  P.append(rank1_factor([int(v)for v in W]))
 assert len(P)==32
 return P
A=[make_proj(h)for h in G['axes']]
E=[]
for j in range(32):
 E.append(tuple(tuple(x*y for x,y in product(A[a][j][0],A[(a+1)%3][j][1]))for a in range(3)))
def exact(S):
 z=[0]*4096
 for s in S:
  for (i,u),(j,v),(k,w) in product(*[[(i,v)for i,v in enumerate(e)if v]for e in s]):
   z[256*i+16*j+k]+=u*v*w
 return z
R=dict(D['full_integral_nonzero_residual'])
assert len(R)==1207 and len(L)==17 and all(all(any(v)for v in l)for l in L)
assert {i:v for i,v in enumerate(exact(L))if v}==R
ref={256*(4*i+j)+16*(4*j+k)+(4*k+i) for i,j,k in product(range(4),repeat=3)}
ALL=E+L
assert exact(ALL)==[int(v in ref)for v in range(4096)]

def rank4(W):
 X=[[Fraction(W[4*i+j])for j in range(4)]for i in range(4)]
 r=0
 for j in range(4):
  s=next((i for i in range(r,4)if X[i][j]),None)
  if s is None:continue
  X[s],X[r]=X[r],X[s]
  for i in range(r+1,4):
   q=X[i][j]/X[r][j];X[i]=[x-q*y for x,y in zip(X[i],X[r])]
  r+=1
 return r
Packs=Counter(tuple(map(rank4,s))for s in ALL)
json_out=dict(binary_lower_F424=17, exact_integral_upper_residual=17, exact_ambient_checked=4096, exterior_trace_one_atoms=32,
             max_absolute_value=max(abs(v)for s in ALL for a in s for v in a),
             physical_rank_profiles=[[list(s),n]for s,n in sorted(Packs.items())],
             slots=ALL)
(p/'verify_F429_D961_integer17_and_M4_integer49.json').write_text(json.dumps(json_out,indent=2)+'\n')
(p/'F429_native_M4_49_integer.in').write_text('16 49\n'+''.join(' '.join(str(v)for leg in s for v in leg)+'\n'for s in ALL))
print('17/4096 residual and 49/4096 full exact; profiles',Packs,'max abs',json_out['max_absolute_value'])
