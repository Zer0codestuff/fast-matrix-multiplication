"""Exact lower-independent replay of the 17 product binary certificate."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json,re
p=Path(__file__).parent
D=p.parent.parent/'astra-D'/'verify-D961-DPS48-universal-binary-residual.json'
raw=D.read_bytes()
assert sha256(raw).hexdigest()=='4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d'
D=json.loads(raw)
U=D['binary_concise_axes']
J=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())
assert J['physical_coordinate_slices']==U
C=(p/'F428_binary_walk_428.log').read_text().splitlines()
line=next(v for v in C if re.match(r'^verified flip rank 17 iteration [0-9]+ terms ',v))
Q=[tuple(map(int,v.split(',')))for v in line.split(' terms ',1)[1].split()]
assert len(Q)==len(set(Q))==17 and all(len(q)==3 and all(1<=x<256 for x in q)for q in Q)

def acc(terms,n):
 X=set()
 for term in terms:
  for pos in product(*(tuple(i for i in range(n)if (u>>i)&1)for u in term)):
   if pos in X:X.remove(pos)
   else:X.add(pos)
 return X
def extract(vec,axes):return sum(((vec>>v)&1)<<i for i,v in enumerate(axes))
S=set(map(tuple,D['binary_concise_support']))
W={(i,j,k) for i,j,k in product(range(8),repeat=3) if (J['projected_tensor_row_bits'][i][j]>>k)&1}
assert acc(Q,8)==S==W and len(S)==124
full={(j//256,(j//16)%16,j%16)for j,c in D['full_integral_nonzero_residual']if c%2}
assert len(full)==1068
def closure(M):
 R={0}
 for x in M:R|={u^x for u in R}
 return R
lifts=[]
for a in range(3):
 M=[0]*256
 for x in full:
  M[16*x[(a+1)%3]+x[(a+2)%3]]^=1<<x[a]
 R=closure(M);assert len(R)==256
 D0={extract(v,U[a]):v for v in R};assert len(D0)==256
 assert all(D0[x^y]==D0[x]^D0[y] for x in range(256)for y in range(256))
 lifts.append(D0)
ambient=[tuple(lifts[a][q[a]]for a in range(3))for q in Q]
assert len(set(ambient))==17 and all(all(q)for q in ambient)
assert acc(ambient,16)==full
# Expect no inadvertent rank-one factors outside the physical D961 crop in upper certificate.
assert all(tuple(extract(v,U[a])for a,v in enumerate(r))==q for q,r in zip(Q,ambient))
out=dict(source='D961 ordinary cyclic F2 residual',source_sha='4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d',
         witness_origin='Mac exact local flip, 428 random seed',iteration=int(line.split()[5]),concise_mode_axes=U,
         binary_slot_factors=[list(v)for v in Q],ambient_binary_slot_factors=[list(v)for v in ambient],
         exact_binary_projection_checks=512,exact_binary_ambient_checks=4096,full_binary_support_cardinality=len(full),ordinary_rank_upper=17)
(p/'verify_F428_D961_rank17.json').write_text(json.dumps(out,indent=2)+'\n')
print(f'17 nonzero atoms; verified {len(S)} / 512 projected support and {len(full)} / 4096 ambient; each marginal lift linear and bijective.')
