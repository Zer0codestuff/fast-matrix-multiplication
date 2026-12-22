"""Verify rational off-reciprocal native witnesses against the full marked residual."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
import sys,json
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),H)
D=H['H']
A=[]
for s in ('-289_961','-15__-289_240'):
 P=p/f'scout_F484_middle_same_colour_flag_hensel_p7_d110_{s}.json'
 if not P.exists():continue
 raw=P.read_bytes();E=json.loads(raw)[0]
 if E['result']['status']!='exact rational':continue
 t=list(map(Q,E.get('t',[-1,-1,-1,'-289/961',-1,-1])))
 assert t[2]*t[3]!=1 and all(x not in (0,1)for x in t)
 C=[[[Q(v)for v in z]for z in u]for u in E['result']['slots']]
 X=D['target'](t,H['IX'])
 L,_=H['maps'](t,X)
 Z=[[[sum(u*v for u,v in zip(l,z))for l in y]for z,y in zip(w,L)]for w in C]
 sg=lambda s:(-1)**sum(s[i]>s[j]for i,j in combinations(range(len(s)),2))
 def det(w,i,j):
  return sum(sg(s)*prod(w[4*a+j[s[m]]]for m,a in enumerate(i))for s in permutations(range(len(j))))
 n=0
 for u in Z:
  for w in u:
   assert any(det(w,j,k)for j,k in product(combinations(range(4),2),repeat=2))
   for j,k in product(combinations(range(4),3),repeat=2):
    assert not det(w,j,k)
    n+=1
 changed=[]
 for k,(u,v) in enumerate(zip(Z,H['A'])):
  x=u[2];y=v[2];j=next(i for i,z in enumerate(y)if z)
  if any(a*y[j]!=b*x[j]for a,b in zip(x,y)):changed.append(k)
 assert changed==list(range(16))
 for (i,j,k),r in zip(H['IX'],X):
  assert sum(a[i]*b[j]*c[k]for a,b,c in Z)==r
 A.append(dict(t=list(map(str,t)),opposite_factors_changed=changed,all_native_Brent=4096,physical_rank_minor_checks=n,
   source_sha256=sha256(raw).hexdigest(),
   core_slots=[[[str(v)for v in w]for w in u]for u in Z]))
 print(t,n,'all native exact; every opposite antipode changed',flush=True)
assert A
out=p/'verify_F490_exact_rational_middle_off_reciprocal.json'
out.write_text(json.dumps(A,indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest())
