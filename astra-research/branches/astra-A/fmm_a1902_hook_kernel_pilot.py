"""Finite-well preliminary for constant-boundary rank-one hook lifts."""
from fmm_a1899_five_packet_exceptional_lift import *
def mx(T, x):return sum((m*c for m,c in zip(T,x)),sp.zeros(*T[0].shape))
def f(W,u,c):
 u=sp.Matrix([u]);c=sp.Matrix(c)
 rv=lambda T:sp.Matrix(list(T))
 Q=sp.Matrix.hstack(*[(T*c).col_join((u*T).T)for T in W])
 if Q.rank()!=4:return
 S=sp.Matrix.hstack(*[rv(mx(W,v))for v in Q.nullspace()])
 A=annih(S)
 P=[W[i]for i in Q.rref()[1]]
 x=sp.symbols('p:4')
 Z=mx(P,x);a=(u*Z*c)[0]
 F=(A*rv(a*Z-(Z*c)*(u*Z))).applyfunc(sp.expand)
 mon=[x[i]*x[j]for i in range(4)for j in range(i,4)]
 F0=sp.Matrix([[sp.Poly(v,*x).coeff_monomial(z)for z in mon]for v in F])
 return F0.rank(),[str(a)],Q
def main():
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 L=prep([[S[k0]for k0 in J]for J in (H[0],H[3])],[0,1,2])
 M=[x[0]for x in L];W=[A0.col_join(sp.zeros(3,4))for A0 in M[0]]+[sp.zeros(3,4).col_join(B0)for B0 in M[1]]
 A=[list(v)for v in it.product(range(-1,2),repeat=6)if next((x for x in v if x),0)==1]
 R=[]
 for j in range(2):
  C=study([M[j]],'C',4,[1],True)
  for c in canon([pt for D in C for pt in D['pts']]):
   out=[]
   for u in A:
    a=f(W,u,c)
    if a is not None:out.append(dict(u=u,quadratic_rank=a[0],corner=a[1]))
   from collections import Counter
   print(j,c,Counter(a['quadratic_rank']for a in out), flush=True)
   R.append(dict(C=c,cases=out))
 with open('FMM-A1902-hook-kernel-pilot-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
