"""Exact integral Tucker extraction for the three fractional D1069 R17 atoms."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import json
p=Path(__file__).parent
D=json.loads((p.parent/'f435-replay/scout_F436_actual_D1069_integer_lifts.json').read_text())[0]
F=[[[Q(v)for v in a]for a in s]for s,b in zip(D['ambient'],D['integral_atoms'])if not b]
assert len(F)==3
def rr(A):
 Z={}
 for q in A:
  p0=list(map(Q,q))
  for i in range(len(p0)):
   t=p0[i]
   if not t:continue
   if i in Z:p0=[v-t*x for v,x in zip(p0,Z[i])]
   else:Z[i]=[v/t for v in p0];break
 return len(Z)
def inv(M):
 n=len(M)
 Z=[list(map(Q,v))+[Q(i==j)for j in range(n)]for i,v in enumerate(M)]
 for j in range(n):
  t=next(i for i in range(j,n)if Z[i][j]);Z[t],Z[j]=Z[j],Z[t]
  d=Z[j][j];Z[j]=[z/d for z in Z[j]]
  for i in range(n):
   if i!=j:
    d=Z[i][j];Z[i]=[x-d*y for x,y in zip(Z[i],Z[j])]
 return [v[n:]for v in Z]
from math import gcd,lcm,prod
def egcd(a,b):
 if not b:return(abs(a),1 if a>=0 else -1,0)
 g,s,t=egcd(b,a%b);return(g,t,s-(a//b)*t)
def mul(A,B):
 return [[sum(u*v for u,v in zip(a,b))for b in zip(*B)]for a in A]
def project(a):
 E=[]
 for s in F:
  if rr(E+[s[a]])>len(E):E.append(s[a])
 k=len(E);A=list(zip(*E))
 I=next(I for I in combinations(range(16),k)if rr([A[i]for i in I])==k)
 Z=inv([A[i]for i in I]);L=mul(A,Z)
 B=[[int(i==j)for j in range(k)]for i in range(k)]
 for a0 in L:
  p=mul([a0],B)[0]
  d=lcm(*(x.denominator for x in p))
  if d==1:continue
  p=[int(d*x)for x in p]
  U=[[int(i==j)for j in range(k)]for i in range(k)]
  for i in range(1,k):
   x,y=p[0],p[i]
   if not y:continue
   g,s,t=egcd(x,y)
   for c in U:c[0],c[i]=s*c[0]+t*c[i],-(y//g)*c[0]+(x//g)*c[i]
   p[0]=g;p[i]=0
  for c in U:c[0]*=d//gcd(d,p[0])
  B=mul(B,U)
 H=mul(L,B)
 assert all(x.denominator==1 for row in H for x in row)
 return I,[[int(x)for x in row]for row in H],inv(B)
P=[project(a)for a in range(3)]
print('chosen projections',P)
I=[z[0]for z in P];L=[z[1]for z in P];B=[z[2]for z in P]
S=[[[sum(c*s[a][j]for c,j in zip(u,I[a]))for u in B[a]]for a in range(3)]for s in F]
T0=[sum(prod(s[a][t[a]]for a in range(3))for s in S)for t in product(range(3),range(2),range(3))]
assert all(v.denominator==1 for v in T0)
print('coordinate tensor and fixed binary-normalized rational slots',T0,S)
T=[int(v)for v in T0]
M=[[[T[6*i+3*a+j]for j in range(3)]for i in range(3)]for a in range(2)]
def det(M):
 return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
Q0=[(a,b)for a,b in product(range(-10,11),repeat=2)if abs(det([[a*M[0][i][j]+b*M[1][i][j]for j in range(3)]for i in range(3)]))==1]
print('unimodular determinant slice',Q0,'M',M)
(p/'scout_F437_fractional_three_packet.json').write_text(json.dumps(dict(projection=I,support_maps=L,tensor=T,slices=M,unimodular=Q0),indent=2)+'\n')
