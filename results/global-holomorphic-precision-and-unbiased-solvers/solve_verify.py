#!/usr/bin/env python3
from fractions import Fraction as F
from random import Random
from itertools import product
import json
rng=Random(401726)
zero=(F(0),F(0));one=(F(1),F(0))
def z(x=0,y=0):return F(x),F(y)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sc(a,t):return a[0]*t,a[1]*t
def cj(a):return a[0],-a[1]
def nm(a):return a[0]**2+a[1]**2
def div(a,b):return sc(mul(a,cj(b)),1/nm(b))
def ssum(a):
 r=zero
 for x in a:r=add(r,x)
 return r
def zeros(n,p):return [[zero for _ in range(p)]for __ in range(n)]
def eye(n):return [[z(i==j) for j in range(n)] for i in range(n)]
def matmul(A,B):return [[ssum(mul(a,b) for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def madd(A,B):return [[add(a,b)for a,b in zip(aa,bb)]for aa,bb in zip(A,B)]
def msub(A,B):return [[sub(a,b)for a,b in zip(aa,bb)]for aa,bb in zip(A,B)]
def msh(A):return [[cj(a)for a in row]for row in zip(*A)]
def inv(A):
 n=len(A);B=[r[:]+e for r,e in zip(A,eye(n))]
 for i in range(n):
  k=next(k for k in range(i,n) if B[k][i]!=zero);B[i],B[k]=B[k],B[i]
  d=B[i][i];B[i]=[div(a,d) for a in B[i]]
  for k in range(n):
   if k!=i:
    c=B[k][i];B[k]=[sub(a,mul(c,b)) for a,b in zip(B[k],B[i])]
 return [r[n:] for r in B]
def psd(A):
 n=len(A);R=[[F(0)]*(2*n)for _ in range(2*n)]
 for i,j in product(range(n),repeat=2):
  a,b=A[i][j];R[i][j]=a;R[i+n][j+n]=a;R[i][j+n]=-b;R[i+n][j]=b
 for i in range(2*n):
  if R[i][i]<0:return False
  if R[i][i]==0:
   if any(R[j][i] for j in range(i+1,2*n)):return False
   continue
  for j in range(i+1,2*n):
   for k in range(i+1,2*n):R[j][k]-=R[j][i]*R[i][k]/R[i][i]
 return True
def norm_le(A,t):
 G=matmul(msh(A),A);n=len(G)
 return psd([[sub(z(t*t if i==j else 0),G[i][j]) for j in range(n)]for i in range(n)])
def norm_ge(A,t):
 G=matmul(msh(A),A);n=len(G)
 return psd([[sub(G[i][j],z(t*t if i==j else 0))for j in range(n)]for i in range(n)])
def floorpow2(v):
 r=F(1)
 while r>v:r/=2
 while 2*r<=v:r*=2
 return r
def qval(x,t):
 D=t/16
 y=tuple(D*(int((a/D+F(1,2))//1)+rng.randint(-2,2)) for a in x)
 assert nm(sub(y,x))<=t*t
 return y
def scale(a,b,h):
 g=nm(a)+nm(b);s=F(1)
 while s*s*g>1:s/=2
 while 4*s*s*g<=1:s*=2
 # s is in [1/(2 sqrt(g)),1/sqrt(g)].
 lo=0;hi=1
 while F(1,hi)>h/4:hi*=2
 # Search [s,2s] on dyadic fine grid, largest square <=1.
 lo=hi;high=2*hi+1
 while high-lo>1:
  mid=(high+lo)//2
  if (s*F(mid,hi))**2*g<=1:lo=mid
  else:high=mid
 s*=F(lo,hi)
 assert (1-h)**2<=s*s*g<=(1+h)**2
 return s
def roundrows(A,rows,t,active=lambda i,j:True):
 B=[r[:] for r in A]
 for i in rows:
  for j in range(len(B[i])):
   if active(i,j):B[i][j]=qval(B[i][j],t)
 return B
counts=dict(cases=0,givens_rotations=0,structural_zero_checks=0,backward_matrix_checks=0,semantic_rank_one_checks=0,triangle_affine_checks=0)
for n in (1,2,3,4,5):
 for p in (1,2,3):
  for case in range(2):
   K=4 if case==0 else 2**(2*n+2)
   d=[F(1,2) if case==0 else F(1,2**(2*(i+1))) for i in range(n)]
   A=[[z((d[i] if i==j else 0)+F(rng.randint(-1,1),2**(8+2*n))) for j in range(n)]for i in range(n)]
   rng.shuffle(A)
   if case==0:
    perm=list(range(n));rng.shuffle(perm);A=[[row[i]for i in perm]for row in A]
   B=[[z(F(rng.randint(-2,2),8*(n+p))) for j in range(p)]for i in range(n)]
   assert norm_le(A,1) and norm_le(B,1) and norm_ge(A,F(1,K))
   beta=floorpow2(F(1,64*K));L=n*(n-1)//2;H=L+1;h0=F(1,16*H)
   tA=floorpow2(beta/(32*H*n));tB=floorpow2(beta/(32*H*(n+p)))
   tx=floorpow2(beta/(64*n*p));tc=floorpow2(beta/(64*n*(n+p)))
   T=eye(n);M=roundrows(A,range(n),tA);C=roundrows(B,range(n),tB)
   def check():
    Ti=inv(T);ea=msub(matmul(Ti,M),A);eb=msub(matmul(Ti,C),B)
    assert norm_le(T,2) and norm_le(Ti,2) and norm_le(ea,beta/8) and norm_le(eb,beta/8)
    counts['backward_matrix_checks']+=1
    return Ti,ea,eb
   check()
   for j in range(n-1):
    for i in range(j+1,n):
     a,b=M[j][j],M[i][j]
     if a==zero and b==zero:continue
     s=scale(a,b,h0);U=eye(n)
     U[j][j]=sc(cj(a),s);U[j][i]=sc(cj(b),s);U[i][j]=sc(neg(b),s);U[i][i]=sc(a,s)
     prev=matmul(inv(M),C)
     M=matmul(U,M);C=matmul(U,C);T=matmul(U,T)
     assert M[i][j]==zero and matmul(inv(M),C)==prev
     # Explicit rank-one Sherman-Morrison test on the current exact state.
     k=next(k for k in range(n) if k>=j)
     if n>j:
      Z=matmul(inv(M),C);V=inv(M);q=sc(z(1,1),tA/4)
      E=zeros(n,n);E[k][k]=q
      h=V[k][k];f=neg(div(q,add(one,mul(q,h))))
      delta=[[mul(f,mul(V[r][k],Z[k][c]))for c in range(p)]for r in range(n)]
      assert msub(matmul(inv(madd(M,E)),C),Z)==delta
      counts['semantic_rank_one_checks']+=1
     M=roundrows(M,[j,i],tA,lambda row,col:col>=j and not(row==i and col==j))
     C=roundrows(C,[j,i],tB)
     for col in range(j):
      for row in range(col+1,n):
       assert M[row][col]==zero;counts['structural_zero_checks']+=1
     assert M[i][j]==zero
     check();counts['givens_rotations']+=1
   Ti,ea,eb=check();R=M;C0=[row[:]for row in C]
   assert all(R[i][j]==zero for i in range(n) for j in range(i))
   assert norm_le(R,3) and norm_le(inv(R),3*K)
   DC=zeros(n,p);Z=zeros(n,p);Ri=inv(R)
   for k in reversed(range(n)):
    w=[div(x,R[k][k])for x in C[k]]
    Q=[qval(x,tx)for x in w];err=[sub(a,b)for a,b in zip(Q,w)]
    Z[k]=Q;DC[k]=[add(a,mul(R[k][k],b))for a,b in zip(DC[k],err)]
    # Confirm the complete-semantic change equals the exact triangular rank-one formula.
    sem_before=matmul(Ri,madd(C0,msub(DC,[[mul(R[k][k],e)for e in err] if i==k else [zero]*p for i in range(n)])))
    sem_after=matmul(Ri,madd(C0,DC))
    delta=[[mul(Ri[i][k],mul(R[k][k],e))for e in err]for i in range(n)]
    assert msub(sem_after,sem_before)==delta
    counts['triangle_affine_checks']+=1
    for i in range(k):
     val=[sub(x,mul(R[i][k],q))for x,q in zip(C[i],Q)]
     C[i]=[qval(x,tc)for x in val]
     DC[i]=[add(d,sub(v,u))for d,v,u in zip(DC[i],C[i],val)]
   assert matmul(R,Z)==madd(C0,DC) and norm_le(DC,beta/16)
   dbc=madd(eb,matmul(Ti,DC));assert norm_le(dbc,beta/4)
   assert matmul(madd(A,ea),Z)==madd(B,dbc)
   truth=matmul(inv(A),B);assert norm_le(msub(Z,truth),beta*K*K)
   real=lambda Q:[[z(a[0])for a in row]for row in Q]
   imag=lambda Q:[[z(a[1])for a in row]for row in Q]
   CR=madd(A,real(ea));CI=imag(ea);CRi=inv(CR)
   assert norm_le(CRi,2*K)
   DA=madd(real(ea),matmul(matmul(CI,CRi),CI))
   DB=madd(real(dbc),matmul(matmul(CI,CRi),imag(dbc)))
   assert matmul(madd(A,DA),real(Z))==madd(B,DB)
   assert norm_le(DA,beta) and norm_le(DB,beta)
   counts['cases']+=1
# Exact scalar geometric coefficient chart for conditional Sherman–Morrison covariance.
for h in (z(F(1,5),F(1,3)),z(F(-2,7)),z(0)):
 t=F(1,8);v=nm(sc(h,t))
 assert v<1
 for d in range(1,11):
  assert sum(t*t*v**k for k in range(d))+t*t*v**d/(1-v)==t*t/(1-v)
counts['geometric_covariance_ledgers']=30
print(json.dumps(counts,sort_keys=True,indent=2))
