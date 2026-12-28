from random import Random
from fractions import Fraction
import itertools,json
R=Random(1701)
out=dict(identity_entries=0,rank_controls=0,grouped_slots=0,integer_frontiers=0)
def mat(n,m):return [[R.randrange(-9,10) for _ in range(m)] for _ in range(n)]
def tr(a):return list(map(list,zip(*a)))
def mul(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def add(*a):return [[sum(xs) for xs in zip(*row)] for row in zip(*a)]
def neg(a):return [[-x for x in row] for row in a]
def sub(a,i,j):return [[a[x][y] for y in j] for x in i]
def rank(a):
 a=[list(map(Fraction,x)) for x in a];r=0
 for j in range(len(a[0])):
  p=next((i for i in range(r,len(a)) if a[i][j]),None)
  if p is None:continue
  a[p],a[r]=a[r],a[p];z=a[r][j];a[r]=[x/z for x in a[r]]
  for i in range(r+1,len(a)):
   z=a[i][j];a[i]=[x-z*y for x,y in zip(a[i],a[r])]
  r+=1
 return r
for a,b,h in itertools.product(range(1,5),range(1,5),range(1,4)):
 m=a+b+h;I=range(a);J=range(a,a+b);L=range(a+b,m);c=2*h+3
 for zero in (False,True):
  K=mat(m,m);K=add(K,tr(K));U=mat(m,c);V=mat(m,c)
  if zero:
   for i in I:
    for j in J:K[i][j]=K[j][i]=0
  UI=sub(U,I,range(c));UJ=sub(U,J,range(c));UL=sub(U,L,range(c))
  VI=tr(sub(V,I,range(c)));VJ=tr(sub(V,J,range(c)));VL=tr(sub(V,L,range(c)))
  left=add(mul(mul(tr(V),K),U),neg(mul(mul(sub(tr(V),range(c),range(m)),sub(K,range(m),I)),UI)),neg(mul(mul(VJ,sub(K,J,range(m))),U)),mul(mul(VJ,sub(K,J,I)),UI))
  right=add(mul(mul(VI,sub(K,I,J)),UJ),mul(add(mul(VI,sub(K,I,L)),mul(VL,sub(K,L,L))),UL),mul(mul(VL,sub(K,L,J)),UJ))
  assert left==right
  out["identity_entries"]+=c*c
  if zero:assert rank(right)<=2*h;out["rank_controls"]+=1
for l in range(3,10):
 for k in range(1,l-1):
  sizes=(k,l-k-1,1);groups=[range(sum(sizes[:i]),sum(sizes[:i+1])) for i in range(3)]
  for idx in itertools.product((0,1),repeat=l):
   val=(sum(idx)==1)
   grouped=[sum(idx[i] for i in g) for g in groups]
   assert val==(sum(grouped)==1 and max(grouped)==1)
   out["grouped_slots"]+=1
for l in range(3,31):
 for m in range(1,101):
  b=((2*l+1)*m)//(2*l-1)
  for q in range(m+1,2*m+1):
   d=q-m
   assert ((2*l-1)*d<=2*m)==(q<=b)
   out["integer_frontiers"]+=1
  if l>=m+1:assert b==m
assert 7*2//5==2
print(json.dumps(out,sort_keys=True,indent=2))
