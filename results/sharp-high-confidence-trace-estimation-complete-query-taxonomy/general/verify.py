#!/usr/bin/env python3
from fractions import Fraction as F
import random, json
rng=random.Random(8134362)
counts={}
def ck(k,b,n=1):
    assert b,k
    counts[k]=counts.get(k,0)+n
def mat(n,m,fn):return [[F(fn(i,j)) for j in range(m)] for i in range(n)]
def eye(n):return mat(n,n,lambda i,j:int(i==j))
def tr(A):return sum(A[i][i] for i in range(len(A)))
def T(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in T(B)] for row in A]
def sub(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def eq(k,A,B):ck(k,A==B,sum(map(len,A)))
def inv(A):
    n=len(A);H=[r+s for r,s in zip([r[:] for r in A],eye(n))]
    for i in range(n):
        p=next(j for j in range(i,n) if H[j][i]); H[i],H[p]=H[p],H[i]
        v=H[i][i];H[i]=[x/v for x in H[i]]
        for j in range(n):
            if i!=j:
                c=H[j][i];H[j]=[x-c*y for x,y in zip(H[j],H[i])]
    return [r[n:] for r in H]
def pinv(A):return mul(inv(mul(T(A),A)),T(A))
def rand(n,m):return mat(n,m,lambda i,j:rng.randrange(-4,5))
def basis(Y):
    cols=[]
    for y in T(Y):
        C=T(cols+[y])
        try:inv(mul(T(C),C))
        except StopIteration:continue
        cols.append(y)
    return T(cols)
for n in range(3,10):
  for w in range(1,min(n,4)+1):
    for kind in range(3):
      for rep in range(2):
        A=rand(n,n)
        if kind==1:A=mul(rand(n,max(1,w-1)),rand(max(1,w-1),n))
        if kind==2:A=mul(T(A),A)
        O=rand(n,w);YO=mul(A,O);C=basis(YO)
        if not C: continue
        k=len(C[0]);P=mul(C,pinv(C)); E0=mul(sub(eye(n),P),A)
        eq('exact_range_projection',mul(P,YO),YO)
        eq('orthogonal_projector',mul(P,P),P);eq('symmetric',P,T(P))
        eq('orthogonal_residual',mul(T(C),E0),mat(k,n,lambda i,j:0))
        while True:
            Psi=rand(n,4*w);H=mul(T(Psi),C)
            try:J=pinv(H);break
            except StopIteration:pass
        Z=T(mul(T(A),Psi)); Ah=mul(C,mul(J,Z));E=sub(A,Ah)
        eq('left_inverse',mul(J,H),eye(k));eq('actual_projector_range',mul(P,Ah),Ah)
        eq('literal_regression_residual',E,sub(E0,mul(C,mul(J,mul(T(Psi),E0)))))
        ck('preissue_trace',tr(Ah)==tr(mul(J,mul(Z,C))))
        ck('adaptive_trace',tr(mul(P,A))==tr(mul(pinv(C),mul(A,C))))
        # Arbitrary nonsingular basis scaling proves exact basis-independence of the regression.
        S=eye(k)
        for i in range(k):
            S[i][i]=F(i+2, i+1)
            for j in range(i+1,k):S[i][j]=F(rng.randrange(-2,3))
        CS=mul(C,S);HS=mul(T(Psi),CS)
        eq('basis_invariance',mul(C,J),mul(CS,pinv(HS)))
        g=rand(n,1);Ag=mul(A,g)
        ck('literal_two_sided_sample',mul(T(g),mul(E,g))==sub(mul(T(g),Ag),mul(T(g),mul(C,mul(J,mul(Z,g))))))
        ck('literal_forward_sample',mul(T(g),mul(E0,g))==mul(T(g),mul(sub(eye(n),P),Ag)))
        if kind==1 and k==len(basis(A)[0]):eq('rank_def_exact',E,mat(n,n,lambda i,j:0))
# Frobenius rare inverse ordered thresholds; exact positive singular squares.
for s in (16,64,256):
  for r in (1,2,4):
    for v in (1,2,4,8,16,128):
      u=v*v; a0=F(1,16)
      vals=[s*min(a0,F(i*i,u)) for i in range(1,r+1)]
      bad=[x for x in vals if x<a0*s]
      ck('rare_inverse_frob_squared',sum(1/x for x in bad)<=F(2*u,s))
      ck('ordered_threshold',all(vals[i-1]>=s*min(a0,F(i*i,u)) for i in range(1,r+1)),r)
# Conditional Bernstein exponent algebra for p=1, 4/3, 3/2, 2 and exact powers of q.
for exp in (12,24,36):
  q=2**exp
  for a,b in ((1,1),(3,4),(2,3),(1,2)):
    qp=2**(exp*a//b)
    for e in (F(1,3),F(1,10),F(1,100),F(1,1024),F(1,2**30)):
      var=e*e*F(qp*qp,q)
      if var<=1:
        ck('low_branch_linear',e*q*qp>=e*e*qp*qp)
        ck('low_branch_variance',e*e*q/(F(q,qp*qp)+F(1,qp*qp))>=q*var/2)
      for D in (F(1),F(2),F(4),F(8)):
        if D>var:continue
        u=e*qp/D
        ck('high_branch_u',u>=F(q,qp)/e and u>=2)
        ck('high_branch_variance',(F(q,qp*qp)/(e*e)+1/(D*D))**-1>=D/2)
        ck('high_branch_linear',e*qp/u==D)
# Exact scalar tolerance inequalities (d^(1/p) replaced by any x>=1).
for x in (F(1),F(2),F(9,4),F(100),F(10**12)):
  for e in (F(1,3),F(49,100),F(1,10),F(1,10**9)):
    h=150*e*x+F(1,4)
    ck('variance_disjoint',h>e*(64*x+h+1))
    sig=min(F(1),1/(264*e*x));g=1-F(1,16)**2
    ck('spike_disjoint',(1-e)*g>66*e*sig*x)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
