from fractions import Fraction as F
import json
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a):return list(map(list,zip(*a)))
def add(a,b):return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def sc(a,t):return [[t*x for x in row] for row in a]
def diag(d):return [[x*int(i==j) for j in range(len(d))] for i,x in enumerate(d)]
def inv(a):
 n=len(a);q=[list(row)+list(irow) for row,irow in zip(a,I(n))]
 for i in range(n):
  j=next(j for j in range(i,n) if q[j][i]);q[i],q[j]=q[j],q[i]
  z=q[i][i];q[i]=[x/z for x in q[i]]
  for j in range(n):
   if j!=i:
    w=q[j][i];q[j]=[x-w*y for x,y in zip(q[j],q[i])]
 return [row[n:] for row in q]
def f2(a):return sum(x*x for row in a for x in row)
def psd2(a):return a[0][0]>=0 and a[1][1]>=0 and a[0][0]*a[1][1]>=a[0][1]**2 and a[0][1]==a[1][0]
c=dict(triangular=0,gram_cells=0,relative_inverse_cells=0,odds_cells=0,shift_cells=0)
for k in (3,7,30,100):
 t=F(1,k);s=2*t/(1+t*t);v=(1-t*t)/(1+t*t)
 T=[[F(1),s,F(0)],[F(0),v,s],[F(0),F(0),v]]
 G=mm(tr(T),T)
 assert all(G[i][i]==1 for i in range(3))
 for d in ((1,1,1),(1024,1,F(1,2**80)),(2**100,2**20,F(1,2**120))):
  D=diag(tuple(map(F,d)));W=mm(mm(inv(D),T),D)
  assert f2(add(W,sc(I(3),-1)))<=f2(add(T,sc(I(3),-1)))
  A=mm(T,D);B=D;E=add(A,sc(B,-1))
  assert mm(E,inv(A))==mm(add(T,sc(I(3),-1)),inv(T))
  assert mm(inv(A),E)==mm(inv(W),add(W,sc(I(3),-1)))
  diff=add(inv(A),sc(inv(B),-1))
  assert mm(A,diff)==add(I(3),sc(T,-1))
  assert mm(diff,A)==add(I(3),sc(W,-1))
  assert mm(mm(inv(D),mm(A,tr(A))),inv(D))==mm(W,tr(W))
  c['triangular']+=1;c['relative_inverse_cells']+=36;c['gram_cells']+=9
for a,b in ((1,1),(2**50,F(1,2**40)),(2**100,2**20),(F(1,2**20),F(1,2**100))):
 a,b=F(a),F(b)
 for e in (F(1,8),F(1,32),F(1,100)):
  J=diag((a*a,b*b));X=[[a*a,e*a*b],[e*a*b,b*b]]
  assert psd2(add(X,sc(J,-(1-e)))) and psd2(add(sc(J,1+e),sc(X,-1)))
  G=mm(X,inv(add(I(2),X)));H=add(I(2),sc(G,-1))
  G0=mm(J,inv(add(I(2),J)));H0=add(I(2),sc(G0,-1))
  # From (1-e)J <= X <= (1+e)J, both transferred directions.
  z=e/(1-e)
  for A,B in ((G0,G),(H0,H)):
   assert psd2(add(A,sc(B,-(1-z)))) and psd2(add(sc(B,1+z),sc(A,-1)))
  assert add(G0,H0)==I(2)
  c['odds_cells']+=8
  R=[[F(2),F(3,5)],[F(0),F(7,3)]]
  Z=inv(R)
  for t in (F(1,2**35),F(1),F(2**55)):
   C=mm(mm(tr(R),G),R);D=mm(mm(tr(R),H),R)
   A=add(C,sc(D,t));L=add(G0,sc(H0,t))
   AC=mm(mm(tr(Z),A),Z)
   assert psd2(add(L,sc(AC,-(1-z)))) and psd2(add(sc(AC,1+z),sc(L,-1)))
   Lp=mm(mm(Z,inv(L)),tr(Z))
   assert Lp==inv(mm(mm(tr(R),L),R))
   c['shift_cells']+=16
print(json.dumps(c,sort_keys=True))
