from fractions import Fraction as F
from itertools import product
import json,random
rng=random.Random(24313)
# Exact E tr((BB^T)^2) in tiny dimensions.
moments=0
for k in range(1,5):
 for l in range(1,5):
  if k*l>14:continue
  total=0;cnt=0
  for bits in product((-1,1),repeat=k*l):
   b=[bits[i*l:(i+1)*l] for i in range(k)]
   total+=sum(sum(b[i][h]*b[j][h] for h in range(l))**2 for i in range(k) for j in range(k));cnt+=1
  assert total==cnt*k*l*(k+l-1);moments+=1
# Exact affine sign variance and mean, arbitrary sparse maps and shifts.
affine=0
for n in range(1,8):
 for _ in range(50):
  rows=rng.randint(1,6)
  M=[[rng.randint(-3,3) for j in range(n)] for i in range(rows)]
  a=[rng.randint(-4,4) for i in range(rows)]
  t0=sum(x*x for r in M for x in r)
  vals=[];errs=[]
  for z in product((-1,1),repeat=n):
   y=[sum(x*v for x,v in zip(r,z)) for r in M]
   vals.append(sum(x*x for x in y))
   errs.append(sum((x+w)**2 for x,w in zip(y,a)))
  c=1<<n
  assert sum(vals)==c*t0
  assert sum(errs)==c*(t0+sum(x*x for x in a))
  H=[[sum(r[i]*r[j] for r in M) for j in range(n)] for i in range(n)]
  var=sum((x-t0)**2 for x in vals)
  assert var==2*c*sum(H[i][j]**2 for i in range(n) for j in range(n) if i!=j)
  affine+=1
# Trace of any missing-coordinate block with signed opposite bank.
trace=0
for _ in range(1000):
 m,k,l=[rng.randint(1,16) for i in range(3)]
 B=[[rng.choice((-1,1)) for j in range(l)] for h in range(k)]
 missing=[rng.sample(range(k),rng.randint(0,k)) for i in range(m)]
 s=sum(sum(B[h][j]**2 for h in I for j in range(l)) for I in missing)
 assert s==l*sum(map(len,missing));trace+=1
# Shift and gap exact constants; global scalar budget.
gaps=0
for g in (F(1),F(1,2),F(1,8),F(1,1024)):
 eta=g/16
 assert (1-2*eta)*(1-g/8)>1-g/2
 assert (1-2*eta)*(1-g/32)>1-g+g/100
 for x in (F(1,64),F(1),F(16),F(1234)):
  for y in (F(1,8),F(2),F(64)):
   assert (x+y)**2/x>=4*y;gaps+=1
print(json.dumps(dict(sign_moments=moments,affine_controls=affine,exact_trace=trace,gap_ledger=gaps),sort_keys=True))
