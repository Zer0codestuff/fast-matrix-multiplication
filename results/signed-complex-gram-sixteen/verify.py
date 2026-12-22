from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import json

names=tuple(range(16))
P=tuple(combinations(range(4),2))
V=((1,0),(0,1),(1,1),(1,-1))
KA=(-2,-2,1,1)
E=(((0,0),(0,0)),((-2,0),(0,-2)),((-1,1),(1,1)),((-1,-1),(-1,1)))
J=((0,1),(-1,0))
A=(((1,0),(0,1)),)+tuple(tuple(tuple(-sum(J[i][k]*E[d][k][j] for k in range(2)) for j in range(2)) for i in range(2)) for d in (1,2,3))
R=tuple(tuple(2 if s in (0,d) else 1 for s in range(4)) for d in range(4))
D=(tuple(F(1) for s in range(4)),)+tuple(tuple(F(1, R[(d%3)+1][s]*R[((d+1)%3)+1][s]) for s in range(4)) for d in (1,2,3))
B=tuple(tuple(tuple(D[i][s]*sum(A[i][p][k]*V[s][k] for k in range(2)) for p in range(2)) for s in range(4)) for i in range(4))
MU=(12,6,6,-3,3,3)
def chi(i,g):return (-1)**((i&g).bit_count())
def m(i,j,k,l):
 return tuple(tuple(sum(KA[s]/(D[k][s]*D[l][s])*B[i][s][p]*B[j][s][q] for s in range(4)) for q in range(2)) for p in range(2))

for (i,j),mu in zip(P,MU):
 k,l=sorted(set(range(4))-{i,j})
 assert m(i,j,k,l)==tuple(tuple(mu*x for x in row) for row in J)
 assert m(k,l,k,l)==((0,0),(0,0))

def normalize_form(terms):
 T=defaultdict(F)
 for a,f in terms:T[a]+=f
 return {a:f for a,f in T.items() if f}
def raw(s,g,bank):
 return normalize_form((4*i+2*bank+p,chi(i,g)*B[i][s][p]) for i,p in product(range(4),range(2)))
general=[(raw(s,g,0),raw(s,g,1)) for s,g in product(range(4),repeat=2)]
squares=[]
for support in [(i,)for i in range(4)]+list(P):
 for p,sgn in product(range(2),(1,-1)):
  a=normalize_form((4*i+k,f) for i in support for k,f in ((p,1),(3-p,sgn)))
  squares.append(a)

def gmul(a,b):
 return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def gplus(a,b):return (a[0]+b[0],a[1]+b[1])
zero=(F(0),F(0))
one=(F(1),F(0))
def s(x):return (F(x),F(0))
def mapx(form,gauss):
 out=defaultdict(lambda:zero)
 for a,c in form.items():
  i,j=divmod(a,4)
  if gauss:
   # x0=u0+i*u1, x1=u2+i*u3, y0=(-u2+i*u3)/2, y1=(u0-i*u1)/2.
   sub=(((0,one),(1,(0,1))),((2,one),(3,(0,1))),((2,(F(-1,2),0)),(3,(0,F(1,2)))),((0,(F(1,2),0)),(1,(0,F(-1,2)))))[j]
  else:sub=((j,one),)
  for b,z in sub:
   idx=4*i+b
   out[idx]=gplus(out[idx],gmul(s(c),z))
 return {a:z for a,z in out.items() if z!=zero}
def verify(gauss):
 gen=[tuple(mapx(a,gauss) for a in ab) for ab in general]
 sq=[mapx(a,gauss)for a in squares]
 def append(out,A,B,c):
  for (a,x),(b,y) in product(A.items(),B.items()):
   out[a,b]=gplus(out[a,b],gmul(s(c),gmul(x,y)))
 def quad(out,j,c):
  for p,sgn in product(range(2),(1,-1)):
   a=sq[4*j+2*p+(sgn<0)]
   append(out,a,a,c*sgn*((-1)**p)/2)
 n=0
 for i,j in product(range(4),repeat=2):
  out=defaultdict(lambda:zero)
  if i==j:quad(out,i,F(1))
  else:
   a,b=sorted((i,j))
   k,l=sorted(set(range(4))-{i,j})
   e=P.index((a,b)); mu=MU[e]
   for (v,g),(X,Y) in zip(product(range(4),repeat=2),gen):
    w=F((1 if i<j else -1)*KA[v]*chi(i^j,g),8*mu)/(D[k][v]*D[l][v])
    append(out,X,Y,w)
    append(out,Y,X,-w)
   quad(out,4+e,F(1,2));quad(out,i,F(-1,2));quad(out,j,F(-1,2))
  for a,b in product(names,repeat=2):
   x,v=divmod(a,4); y,w=divmod(b,4)
   if gauss:e=int(v==w)
   else:e={(0,3):1,(3,0):1,(1,2):-1,(2,1):-1}.get((v,w),0)
   assert out[a,b]==s(e if (x,y)==(i,j) else 0),(gauss,i,j,a,b,out[a,b])
   n+=1
 return n
print(json.dumps({'complex_transpose_words':verify(True),'signed_words':verify(False),'general':len(general),'square_completion':len(squares),'six_2_by_2_pivots':list(MU)},sort_keys=True))
