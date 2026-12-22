"""Direct exact checkerboard rank certificate; no interpolation of CP entries."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
from hashlib import sha256
import json,sys
p=Path(__file__).parent
P=p/'verify_F497_middle_line_symbolic.py'
s=P.read_text()
a=s.index("P=p/'scout_F495_samples")
b=s.index('O=[]',a)
c=s.index('T=target(xyz)',b)
pre=s[:a]+s[b:c]
pre=pre.replace("x=F(-1); y=F(v)if a==1 else F(-1)","x=F(u)if a==1 else F(-1); y=F(v)if a==1 else F(-1)")
pre=pre.replace('O=[]','src=G["H"];J=G["IX"];xyz=src["P0"]\nO=[]')
exec(compile(pre,str(P),'exec'),globals())
def ev(f):
 d=f.b(-1,-1);assert d
 return f.a(-1,-1)/d
def grref(A,n):
 W=[r[:]for r in A];J=[]
 for j in range(n):
  k=next((k for k in range(len(J),len(A))if W[k][j] and ev(W[k][j])),None)
  if k is None:continue
  i=len(J);J.append(j)
  W[i],W[k]=W[k],W[i];h=W[i][j];W[i]=[x/h for x in W[i]]
  for k in range(len(W)):
   if k==i:continue
   h=W[k][j]
   if h:W[k]=[x-h*y for x,y in zip(W[k],W[i])]
 assert all(not w for row in W[len(J):]for w in row)
 return W[:len(J)],J
def orth(A,n):
 R,J=grref(A,n)
 out=[]
 for j in range(n):
  if j in J:continue
  x=[F(int(i==j))for i in range(n)]
  for i,k in enumerate(J):x[k]=-R[i][j]
  out.append(x)
 return out
def inv(A):
 n=len(A)
 W,J=grref([r[:]+[F(int(i==j))for j in range(n)]for i,r in enumerate(A)],n)
 assert J==list(range(n));return [r[n:]for r in W]
def mm(A,B):
 return [[sum((a*b for a,b in zip(u,v)if a and b),z)for v in zip(*B)]for u in A]
def trans(A):return list(map(list,zip(*A)))
def arr(A,n):return [A[i:i+n]for i in range(0,len(A),n)]
T=target(xyz)
L=[]
for a in range(2):
 FL=target([G['IX'][k]for i in range(16)for k in G['fidx'][a][i]])
 C=arr(FL,8);I=inv([C[i]for i in G['axes'][a]])
 L.append(mm(C,I))
C0=[[[T[64*i+8*j+k]for k in range(8)]for j in range(8)]for i in range(8)]
flag=[[],[]];groups=[[[0,10],[1,8],[4,13],[7,11]],[[2,6],[3,15],[5,9],[12,14]]]
for a in range(2):
 for pair in groups[a]:
  j=pair[0];B0=[F(Q(q.numerator,q.denominator))for q in G['X'][j][a]]
  B0=arr(B0,4)
  if a==0:B0=trans(B0)
  N=orth(B0,4);assert len(N)==2
  U=[[sum((N[j][k]*L[a][4*k+i if a==0 else 4*i+k][h]for k in range(4)),z)for h in range(8)]for j,i in product(range(2),range(4))]
  V=orth(U,8);assert len(V)==2
  flag[a].extend(V)
print('frozen pair spaces exact',flush=True)
B=[inv(trans(V))for V in flag]
D=[mm(mm(B[0],[[C0[i][j][k]for j in range(8)]for i in range(8)]),trans(B[1]))for k in range(8)]
def mat_ranks(S):
 Q0=[[S[i][j][k]for j,k in product(range(4),range(8))]for i in range(2)]
 Q1=[[S[i][j][k]for i,k in product(range(2),range(8))]for j in range(4)]
 Q2=[[S[i][j][k]for i,j in product(range(2),range(4))]for k in range(8)]
 r=[]
 for W in (Q0,Q1,Q2):
  _,J=grref(W,len(W[0]));r.append(len(J))
 assert r==[2,2,2],r
def select(B):
 I=next(i for i in combinations(range(len(B)),2)if any(ev(B[i[0]][j]*B[i[1]][k]-B[i[1]][j]*B[i[0]][k])for j,k in combinations(range(len(B[0])),2)))
 return I
def d2(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def discr(S):
 J=select([[S[i][j][k]for i,k in product(range(2),range(8))]for j in range(4)])
 K=select([[S[i][j][k]for i,j in product(range(2),range(4))]for k in range(8)])
 A,B=[[[S[i][j][k]for j in J]for i in range(2)]for k in K]
 if not ev(d2(A)):A=[[v+w for v,w in zip(x,y)]for x,y in zip(A,B)]
 if not ev(d2(A)):A,B=B,A
 aa=d2(A);c=d2(B)
 b=A[0][0]*B[1][1]+A[1][1]*B[0][0]-A[0][1]*B[1][0]-A[1][0]*B[0][1]
 assert aa and ev(aa)
 return b*b-4*aa*c
def sqclass(f):
 a,P=f.a.factor();b,Q=f.b.factor()
 w=F(a/b);H=F(1)
 for R,L,d in ((P,F(1),1),(Q,F(1),-1)):
  for k,r in R:
   if r%2:w=w*F(k) if d==1 else w/F(k)
   for _ in range(r//2):H=H*F(k)if d==1 else H/F(k)
 assert w*H*H==f
 return w
def is_square(f):
    from math import isqrt
    if not f:return True
    a,P=f.a.factor();b,Q=f.b.factor()
    q=a/b
    return q>0 and isqrt(int(q.numerator))**2==int(q.numerator) and isqrt(int(q.denominator))**2==int(q.denominator) and all(j%2==0 for k,j in P+Q)
x,y=F(u),F(v)
baseclasses=[(-x)*(1-x)*(1-y)/F(4),(-y)*(1-x)*(1-y)/F(4)]
ZZ=[]
for a,i in product(range(2),range(4)):
 I=[2*j+k for j,k in product(range(4),range(2))if (i+j)%2==1-a]
 if a==0:T0=[[[D[k][2*i+s][j]for k in range(8)]for j in I]for s in range(2)]
 else:T0=[[[D[k][j][2*i+s]for k in range(8)]for j in I]for s in range(2)]
 mat_ranks(T0);d=discr(T0);assert d
 w=sqclass(d)
 assert is_square(d/baseclasses[a]);assert ev(d)
 print('strip',a,i,'multilinear rank222, discr square class',w.str(),flush=True)
 ZZ.append(dict(side=a,strip=i,rank=(2,2,2),discriminant=d.str(),representative=w.str()))
P=p/'verify_F505_checkerboard_middle_surface.json'
P.write_text(json.dumps(ZZ,indent=2)+'\n')
print(sha256(P.read_bytes()).hexdigest())
