#!/usr/bin/env python3
"""Independent exact tape and polynomial check of the binary-full ternary pencil."""
import json,itertools
from fractions import Fraction as F
from pathlib import Path
P=Path(__file__).parent
D=json.loads((P/'ternary_small_pencil_result.json').read_text())
A=D['A'];B=D['C'];S=D['change_of_basis_mod8'];M=D['pencil_normal_mod8']
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def mm(X,Y):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*Y)]for row in X]
def det(M):
 return sum((1 if sum(u>v for j,u in enumerate(p) for v in p[j+1:])%2==0 else -1)
            *M[0][p[0]]*M[1][p[1]]*M[2][p[2]] for p in itertools.permutations(range(3)))
def mod(X,p):return [[x%p for x in u]for u in X]
def inv(M):
 X=[list(map(F,row))+list(map(F,u)) for row,u in zip(M,eye(3))]
 for i in range(3):
  j=next((k for k in range(i,3) if X[k][i]),None)
  if j is None:return
  X[i],X[j]=X[j],X[i];X[i]=[x/X[i][i] for x in X[i]]
  for j in range(3):
   if j!=i:X[j]=[x-X[j][i]*y for x,y in zip(X[j],X[i])]
 return [r[3:]for r in X]
def inv8(M):
 X=inv(M);return [[v.numerator*pow(v.denominator,-1,8)%8 for v in L]for L in X]
def col(U,i):return [r[i] for r in U]
def sub(X,Y):return [[a-b for a,b in zip(u,v)]for u,v in zip(X,Y)]
def mt(u,v):return [[a*b for b in v]for a in u]
def plus(X,Y):return [[a+b for a,b in zip(u,v)]for u,v in zip(X,Y)]
def tape(L,p=None):
 def f(i,j,k):return sum(u[i]*v[j]*w[k] for u,v,w in L)
 V=[[[f(i,j,k) for j in range(3)] for i in range(3)] for k in range(2)]
 if p:V=list(map(lambda X:mod(X,p),V))
 return V
def diag(Z):return [[Z[i] if i==j else 0 for j in range(3)]for i in range(3)]
assert all(abs(v)<=1 for row in A+B for v in row)
H=mm(inv(A),B);assert mod(mm(mm(inv8(S),H),S),8)==M
assert M==[[3,4,0],[4,3,0],[0,0,6]]
assert mod(mm(sub(M,diag([3]*3)),sub(M,diag([3]*3))),8)==diag([0,0,1])
T=mm(A,S);U=inv8(S)
T4=[(col(T,i),U[i],[1,M[i][i]]) for i in range(3)]
assert tape(T4,4)==[mod(A,4),mod(B,4)]
D0=D['rank1_correction_normal_mod8']; assert D0==mt([4,4,0],[1,1,0])
T8=[(col(T,i),U[i],[1,(M[i][i]-D0[i][i])%8]) for i in range(3)]
T8.append((col(mm(T,D0),0),[a+b for a,b in zip(U[0],U[1])],[0,1]))
assert tape(T8,8)==[mod(A,8),mod(B,8)]
p=lambda x:det(sub(diag([x]*3),H))
assert all(p(x)==(x+1)*(x*x-5*x+2) for x in range(-2,3))
# Rational rank-four certificate via cyclic companion and a rank-one last-column correction.
for v0 in itertools.product(range(-1,2),repeat=3):
 X0=[[w] for w in v0];X1=mm(H,X0);X2=mm(H,X1)
 R=[[*x,*y,*z]for x,y,z in zip(X0,X1,X2)]
 if det(R)!=0:break
else:raise AssertionError
N=mm(mm(inv(R),H),R)
assert col(N,0)==[0,1,0] and col(N,1)==[0,0,1]
C=[[0,0,0],[1,0,-2],[0,1,3]] # x(x-1)(x-2)
U0=[[2,0,0],[-3,-2,-1],[1,1,1]]
assert mm(C,U0)==mm(U0,diag([0,1,2]))
P0=mm(R,U0);P1=inv(P0)
TQ=[(col(mm(A,P0),i),P1[i],[1,i]) for i in range(3)]
TQ.append((col(mm(mm(A,R),sub(N,C)),2),inv(R)[2],[0,1]))
assert tape(TQ)==[A,B]
out=dict(det_A=det(A),det_P8=det(S),matrix_H=[[str(v) for v in row]for row in H],
         char_poly="(x+1)(x^2-5x+2)",literal_target_coefficients=18,three_term_mod4=T4,
         four_term_mod8=T8,four_term_rational=TQ)
res=json.loads(json.dumps(out,default=str))
(P/'verify_ternary_small_pencil_result.json').write_text(json.dumps(res,indent=2)+chr(10))
print(json.dumps({k:v for k,v in res.items() if not k.startswith(('three_', 'four_'))},sort_keys=True))
