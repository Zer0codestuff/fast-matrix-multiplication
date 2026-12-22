"""Independent Cayley–Dickson sign/Fano and formal Laurent expansion replay."""
from itertools import product
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-C'/'C-FMM-1157-SELF-CONTAINED-23-CERT.json'
raw=P.read_bytes()
assert sha256(raw).hexdigest()=='1d9b7683164b85518c40783916aba7a9b26c373de9e6730fc84bdc30b4b9b891'
D=json.loads(raw)
Q=((1,1,1,1),(1,-1,1,-1),(1,-1,-1,1),(1,1,-1,-1))
def cd(a,b):
 x,y=a&3,b&3
 if a<4 and b<4:s=Q[x][y]
 elif a<4:s=Q[y][x]
 elif b<4:s=Q[x][y]*(-1 if y else 1)
 else:s=-Q[y][x]*(-1 if y else 1)
 return a^b,s
cycle=lambda x,t:(x+t-1)%7+1 if x else 0
O={}
for a in range(8):
 O[0,a,a]=1;O[a,0,a]=1
 if a:O[a,a,0]=-1
for d in range(7):
 i,j,k=(cycle(x,d)for x in (1,2,4))
 for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
  assert (a,b,c) not in O and (b,a,c) not in O
  O[a,b,c]=1;O[b,a,c]=-1
assert len(O)==64
P=D['basis_original_indices'];S=D['basis_signs']
for i,j,k in product(range(8),repeat=3):
 z,w=cd(P[i],P[j]);assert O.get((i,j,k),0)==(S[i]*S[j]*S[k]*w if P[k]==z else 0)
A=[tuple(v)for v in D['orbit_A_integer']]
F=[tuple(v)for v in D['finite_orbit_integer']]
shifts=D['cyclic_displacement']
rot=lambda a,t:tuple(a[cycle(i,-t)]for i in range(8))
aff=[(v,rot(v,d))for v,d in zip(A,shifts)]
V=[z[1]for z in aff]
allchecks=0
for i,j,k in product(range(8),repeat=3):
 out=[0]*4
 for t in range(7):
  for u,v,w in product(range(2),repeat=3):
   a=rot(aff[0][u],t)[i];b=rot(aff[1][v],t)[j];c=rot(aff[2][w],t)[k]
   q=u+v+w;out[q]+=a*b*c*(1-(-1)**q)
  out[1]+=2*rot(F[0],t)[i]*rot(F[1],t)[j]*rot(F[2],t)[k]
 for z,(a,b,c) in D['fixed_integer_weighted_rows']:
  out[1]+=2*z*a[i]*b[j]*c[k]
 assert out==[0,32*O.get((i,j,k),0),0,2*sum(rot(V[0],g)[i]*rot(V[1],g)[j]*rot(V[2],g)[k]for g in range(7))]
 allchecks+=4
assert 2*7+7+len(D['fixed_integer_weighted_rows'])==23
(p/'verify_F438_C1157_octa_fano_tape.json').write_text(json.dumps(dict(cayley_vs_fano=512,full_formal_laurent_coefficient_checks=allchecks,terms=23,characteristic_two_excluded=True),indent=2)+'\n')
print('512 exact independent signed Cayley–Dickson/Fano matches; 2,048 exact cleared formal coefficients; 23 products.')
