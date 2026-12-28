import sympy as s
import random,json
from collections import Counter
R=s.Rational; I=s.I; k=Counter();rng=random.Random(3271121)
def n2(A):return s.expand(sum(s.conjugate(x)*x for x in A))
def eq(a,b,t):
 assert s.expand(a-b)==0,(t,a,b)
 k[t]+=1
def com(A,B):return A*B-B*A
def simp(A):return A.applyfunc(s.expand)
for n in [2,3,4,5]:
 for m in [2,3,4]:
  for trial in range(5):
   A=[s.Matrix(n,n,lambda i,j:R(rng.randrange(-3,4),8*n)+I*R(rng.randrange(-3,4),8*n)) for _ in range(m)]
   E=[simp(com(a,a.conjugate().T)) for a in A]
   H=[(a+a.conjugate().T)/2 for a in A];K=[(a-a.conjugate().T)/(2*I) for a in A]
   for i in range(m):
    eq(n2(com(H[i],K[i])),n2(E[i])/4,"within_pair")
    for j in range(i):
     src=n2(com(A[i],A[j]));adj=n2(com(A[i].conjugate().T,A[j]))
     eq(adj-src,s.trace(E[i]*E[j]),"exact_trace_identity")
     eq(n2(com(A[i],A[j].conjugate().T)),adj,"adjoint_pair")
     cross=sum(n2(com(a,b)) for a in (H[i],K[i]) for b in (H[j],K[j]))
     eq(cross,src+s.trace(E[i]*E[j])/2,"transformed_cross")
   U=H+K
   eq(sum(n2(com(U[i],U[j])) for i in range(2*m) for j in range(i)),sum(n2(com(A[i],A[j])) for i in range(m) for j in range(i))+n2(sum(E,s.zeros(n)))/4,"aggregate_identity")
# Actual rational Gaussian unitary Cayley pair and projection guards.
X=s.diag(1,-1);Y=s.Matrix([[0,1],[1,0]]);Id=s.eye(2)
for t in [R(1,2),R(1,3),R(1,8),R(1,128),R(1,1000)]:
 A=simp((Id+I*t*X)*(Id-I*t*X).inv());B=simp((Id+I*t*Y)*(Id-I*t*Y).inv())
 eq(n2(A*A.conjugate().T-Id),0,"actual_unitary");eq(n2(B*B.conjugate().T-Id),0,"actual_unitary")
 assert n2(com(A,B))<=128*t**4;k["commutator_quadratic"]+=1
 for Z in [A,B]:
  a,b=Z[0,0],Z[1,1]
  lens=[s.sqrt(s.expand(c*s.conjugate(c))) for c in (a,b)]
  P=s.diag(*[c/r if r else 1 for c,r in zip((a,b),lens)])
  eq(n2(Z-P),2*sum(1-r for r in lens),"actual_phase_loss")
  assert n2(Z-P)<=2*(2-sum(r*r for r in lens));k["phase_factor"]+=1
print(json.dumps({"checks":dict(sorted(k.items())),"total":sum(k.values())},sort_keys=True,indent=2))
