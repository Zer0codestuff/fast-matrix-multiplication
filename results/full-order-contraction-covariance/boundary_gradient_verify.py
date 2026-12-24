from fractions import Fraction as F
from itertools import product
import json
def out(x):return [[a*b for b in x] for a in x]
def zeros(n):return [[F(0)]*n for _ in range(n)]
def add(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def sc(a,A):return [[a*x for x in row] for row in A]
def outerbank(cols):
 z=zeros(len(cols[0]))
 for c in cols:z=add(z,out(c))
 return z
def sketch(A,B,r,ha,hb,sa,sb,join,n):
 z=[[F(0)]*n for _ in range(r)]
 for i,a in enumerate(A):
  for j,b in enumerate(B):
   q=ha[i]^hb[j];s=sa[i]*sb[j]
   for k,x in enumerate(join(a,b)):z[q][k]+=s*x
 return z
def seeds(a,b,r):
 for h in product(range(r),repeat=a+b):
  for s in product([-1,1],repeat=a+b):yield h[:a],h[a:],s[:a],s[a:]
def vprod(a,b):
 return [x*y for x in a for y in b]
def rawpair(x,k):
 return [x[0]*t for t in k]+[x[1]*t for t in k]
def whitepair(x,e):
 n=len(x)//2
 return vprod(x[:n],e)+vprod(x[n:],e)
Z=[(F(2),F(-1)),(F(-1),F(3))]
K=[[F(2),F(1)],[F(-1),F(2)]]
white=[[F(1),F(0)],[F(0),F(1)]]
a,ad=F(2),F(-1,3)
scaled=[(a*x,a*dx+ad*x) for x,dx in Z]
target=[whitepair(rawpair(z,k),e) for z,k,e in product(scaled,K,white)]
T=outerbank(target)
total=zeros(8);count=0
for h1,h2,s1,s2 in seeds(2,2,1):
 first=sketch(scaled,K,1,h1,h2,s1,s2,rawpair,4)
 # Actual forward bank value/derivative separately, use same seeds.
 fv=sketch([[x[0]] for x in scaled],K,1,h1,h2,s1,s2,vprod,2)
 fd=sketch([[x[1]] for x in scaled],K,1,h1,h2,s1,s2,vprod,2)
 assert first==[x+y for x,y in zip(fv,fd)]
 for h3,h4,s3,s4 in seeds(1,2,2):
  result=sketch(first,white,2,h3,h4,s3,s4,whitepair,8)
  actualv=sketch(fv,white,2,h3,h4,s3,s4,vprod,4)
  actuald=sketch(fd,white,2,h3,h4,s3,s4,vprod,4)
  assert result==[x+y for x,y in zip(actualv,actuald)]
  total=add(total,outerbank(result));count+=1
assert sc(F(1,count),total)==T
# Merging o_v identical white external columns with sqrt(o_v) preserves entire augmented Gram.
one=[whitepair([x,dx],e) for x,dx in scaled for e in white]
assert outerbank(one*4)==outerbank([[2*x for x in c] for c in one])
# Orthogonal symmetric basis sum-of-squares, using unnormalized offdiag with weight 1/2.
normchecks=0
for d in range(1,9):
 S=zeros(d)
 for i in range(d):
  S[i][i]+=1
  for j in range(i+1,d):
   S[i][i]+=F(1,2);S[j][j]+=F(1,2)
 assert all(S[i][j]==(F(d+1,2) if i==j else 0) for i in range(d) for j in range(d))
 normchecks+=d*d
print(json.dumps(dict(nested_exact_draws=count,augmented_entries=64,white_merge_entries=16,symmetric_basis_entries=normchecks),sort_keys=True))
