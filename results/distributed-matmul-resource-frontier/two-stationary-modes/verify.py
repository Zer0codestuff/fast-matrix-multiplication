from fractions import Fraction as F
from itertools import product
import random,json

def v(x):return tuple(sum(x)-a for a in x)
def w(x):
 a,b,c=sorted(map(F,x),reverse=True)
 return a+b if c*(a+b)<=a*b else (a*b+a*c+b*c)**2/(4*a*b*c)
faces=0;slices=0;cells=0
for A in product(range(9),repeat=3):
 s=v(A)
 for pi,g in product(range(1,9),range(9)):
  st=[k for k in range(3) if s[k]>pi+g]
  if len(st)!=2:continue
  k=next(k for k in range(3) if k not in st)
  if g<s[k]:continue
  B=list(A);B[k]-=pi
  assert min(B)>=0 and w(B)>=s[k]
  p=v(B);assert all(p[i]==s[i]-pi for i in st) and p[k]==s[k];faces+=1
assert w((3,1,1))==F(49,12)
for pi,t in product(range(1,11),range(1,51)):
 t=F(1,t);D=2+t-t/(1+2*t);assert (pi*D-2*pi)/t==2*pi*t/(1+2*t)
rng=random.Random(9384)
for n,m,k in product(range(1,6),repeat=3):
 A=[[rng.randrange(-5,6) for _ in range(m)] for _ in range(n)];B=[[rng.randrange(-5,6) for _ in range(k)] for _ in range(m)]
 C=[[sum(A[i][h]*B[h][j] for h in range(m)) for j in range(k)] for i in range(n)]
 for axis,dim in enumerate((n,m,k)):
  for P in range(1,dim+1):
   R=[[0]*k for _ in range(n)]
   for p in range(P):
    lo=p*dim//P;hi=(p+1)*dim//P
    coords=[range(n),range(m),range(k)];coords[axis]=range(lo,hi)
    for i,h,j in product(*coords):R[i][j]+=A[i][h]*B[h][j];cells+=1
   assert R==C;slices+=1
print(json.dumps({'exact_faces':faces,'rational_face_limits':500,'actual_slices':slices,'literal_integer_products':cells},sort_keys=True,indent=2))
