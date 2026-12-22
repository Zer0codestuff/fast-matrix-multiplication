"""Look for recompressible two-strip packets via exact 4x4 paired-span minors."""
from pathlib import Path
from itertools import product, permutations,combinations
from hashlib import sha256
from random import Random
import json
p=Path(__file__).parent
P=p/'verify_F507_checkerboard_full_six.py'
Z=globals().copy();Z['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor a,i')[0],str(P),'exec'),Z)
A=Z['A'];zero=Z['H']['zero'];base=Z['B0'];R=Random(139)
PS=list(permutations(range(4)))
SP=[(-1)**sum(s[i]>s[j]for i,j in combinations(range(4),2))for s in PS]
def prod(X):
 x=Z['H']['one']
 for q in X:x*=q
 return x
def determinant(A,J):
 return sum((c*prod(A[i][J[s[i]]]for i in range(4))for c,s in zip(SP,PS)),zero)
O=[]
for a,i in product(range(2),repeat=2):
 I=[2*j+k for j,k in product(range(4),range(2))if(i+j)%2==1-a]
 H=[[A[k][2*b+s][j] if a==0 else A[k][j][2*b+s] for j,k in product(I,range(8))]for b,s in product((i,i+2),range(2))]
 H=[Z['reduce_polys'](r)for r in H]
 old=list(combinations(range(32),4));R.shuffle(old)
 g=zero;checks=[]
 for m in old[:128]:
  d=determinant(H,m)
  if not d:continue
  checks.append(m)
  g=g.gcd(d)
  if g.total_degree()==0:break
  if len(checks)==1:print('a,i',a,i,'first',g.total_degree(),flush=True)
 f,Z0=g.factor()
 print('a,i',a,i,'nonzero minors',len(checks),'degrees',[(int(p.total_degree()),s)for p,s in Z0],flush=True)
 O.append(dict(axis=a,paired_strips=(i,i+2),pivots=checks,minors_tested=len(checks),gcd_factors=[(str(p),k)for p,k in Z0]))
P=p/'verify_F512_same_parity_pairspan_divisor_scan.json'
P.write_text(json.dumps(O,indent=2)+'\n')
print(sha256(P.read_bytes()).hexdigest())
