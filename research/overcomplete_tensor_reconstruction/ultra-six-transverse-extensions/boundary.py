#!/usr/bin/env python3
"""Even-dimensional endpoint: reconstruct using supplied determinant factors."""
from transverse import *
import random
def det(A):
 B=[list(map(Q,v))for v in A];n=len(B);v=Q(1)
 for j in range(n):
  t=next((i for i in range(j,n)if B[i][j]),None)
  if t is None:return Q(0)
  if t!=j:B[t],B[j]=B[j],B[t];v=-v
  x=B[j][j];v*=x
  for i in range(j+1,n):
   if B[i][j]:
    c=B[i][j]/x;B[i][j:]=[u-c*w for u,w in zip(B[i][j:],B[j][j:])]
 return v
def scale(M,t):return [[t*x for x in r]for r in M]
def pmul(A,B):
 C=[Q(0)]*(len(A)+len(B)-1)
 for j,x in enumerate(A):
  for i,y in enumerate(B):C[i+j]+=x*y
 return C
def polytrim(A):
 A=list(A)
 while A and not A[-1]:A.pop()
 return A
def rem(A,B):
 A=polytrim(A);B=polytrim(B);assert B
 while len(A)>=len(B):
  j=len(A)-len(B);v=A[-1]/B[-1]
  for i,x in enumerate(B):A[i+j]-=v*x
  A=polytrim(A)
 return A
def gcd(A,B):
 while B:A,B=B,rem(A,B)
 return A
def interp(vals):
 L=len(vals);out=[Q(0)]*L
 for i,v in enumerate(vals):
  if not v:continue
  p=[Q(1)]
  for j in range(L):
   if i!=j:p=pmul(p,[-Q(j,i-j),Q(1,i-j)])
  out=[a+v*b for a,b in zip(out,p)]
 return out
def ev(v,t):return sum(x*t**i for i,x in enumerate(v))
def adj(A):
 q=det(A)
 if q:return scale(inv(A),q)
 n=len(A)
 return [[(-1)**(i+j)*det([r[:i]+r[i+1:] for l,r in enumerate(A)if l!=j])for j in range(n)]for i in range(n)]
def cofactor_space(polys,f,n):
 constraints=[]
 for r in polys:
  z=[rem(p,f)for p in r]
  constraints.extend([[p[i]if i<len(p)else 0 for p in z]for i in range(len(f)-1)])
 return kernel(constraints,n)
def endpoint(A,factors):
 # factors[i] gives the two degree-k affine factors of the fixed-i pencil.
 # Their ordering must come from the same ordering of the global ternary
 # factors. This replay takes them as input, rather than factoring.
 n=len(A[0]);k=n//2;cols=[[],[]];rs=[[],[]]
 for i in range(3):
  j,l=[t for t in range(3)if t!=i]
  C0=comm(A[i],A[j]);C1=comm(A[i],A[l])
  f,g=factors[i]
  assert len(polytrim(f))==len(polytrim(g))==k+1
  assert len(gcd(f,g))==len(gcd(f,[i*v for i,v in enumerate(f)if i]))==len(gcd(g,[i*v for i,v in enumerate(g)if i]))==1
  assert all(det(add(C0,scale(C1,t)))==ev(f,t)*ev(g,t)for t in range(n+1))
  Qs=[adj(add(C0,scale(C1,t)))for t in range(n)]
  P=[[interp([Q0[i][j]for Q0 in Qs])for j in range(n)]for i in range(n)]
  for mode,(f0,f1) in enumerate(((f,g),(g,f))):
   cols[mode].append(tr(cofactor_space(P,f0,n)));rs[mode].append(cofactor_space(tr(P),f1,n))
 return [analysis(A,k,True,spaces=(rs[j],cols[j])) for j in range(2)]
def form(bases):
 k=len(bases[0][0]);V=hcat(bases[0],bases[1]);W=mm(inv(V),bases[2]);A=W[:k];B=W[k:];scalar=det(V)
 return lambda x,y,z:scalar*det(sub(add(scale(I(k),x),scale(B,y)),scale(A,z)))
def plant(n,k,seed):
 r=n+k;rng=random.Random(seed);H=I(r)
 for _ in range(14*r):
  i,j=rng.sample(range(r),2);c=rng.choice((-1,1))
  H[i]=[x+c*y for x,y in zip(H[i],H[j])]
 G=inv(H); eig=[list(range(r))]+[rng.sample(range(-3*r,3*r),r)for _ in range(2)]
 F=[mm(mm(H,[[v*(i==j)for j in range(r)]for i,v in enumerate(E)]),G)for E in eig]
 A=[[s[:n]for s in v[:n]]for v in F]
 L=[[s[n:]for s in v[:n]]for v in F];R=[[s[:n]for s in v[n:]]for v in F]
 p=form(L);q=form([tr(v)for v in R]);C0,C1,C2=[comm(A[i],A[j])for i,j in C(range(3),2)]
 for y,z in itertools.product(range(n+1),repeat=2):
  assert det(add(C0,add(scale(C1,y),scale(C2,z))))==p(1,y,z)*q(1,y,z)
 left=[];right=[]
 for i in range(3):
  j,l=[t for t in range(3)if t!=i]
  left.append(interp([det(hcat(L[i],add(L[j],scale(L[l],t))))for t in range(k+1)]))
  right.append(interp([det(R[i]+add(R[j],scale(R[l],t)))for t in range(k+1)]))
  for t in range(k+1):
   w=[(1,t,0),(-1,0,t),(0,-1,-t)][i]
   assert ev(left[-1],t)==p(*w) and ev(right[-1],t)==q(*w)

 conics=[]
 if k==2:
  for f in (p,q):
   B0=I(3);diag0=[f(*v)for v in B0]
   G=[[diag0[i]if i==j else (f(*(a+b for a,b in zip(B0[i],B0[j])))-diag0[i]-diag0[j])/2 for j in range(3)]for i in range(3)]
   z=det(G);assert z;conics.append(z)
 return A,eig,list(zip(left,right)),conics

def main():
 from pencil_examples import verify
 out=[]
 for n in (4,6,8,10):
  k=n//2;seed=1643
  A,eig,fac,conics=plant(n,k,seed);z=endpoint(A,fac)
  assert z[0]["status"]=="unique commuting extension"
  count,qs=verify(A,eig,z[0],n,k)
  assert analysis(A,k,False,True)["status"]=="not transverse: intersection dimension"
  alternate=None
  if z[1]["status"]=="unique commuting extension":
   E=z[1]["extension"][0];size=len(E)
   f=interp([det(sub(scale(I(size),t),E))for t in range(size+1)])
   assert len(gcd(f,[i*v for i,v in enumerate(f) if i]))==1
   alternate=f
  out.append({"n":n,"k":k,"rank":n+k,"seed":seed,"ordered_factor_pencils":fac,"nondegenerate_conic_determinants":conics,"assignments":[q["status"]for q in z],"wrong_assignment_witness":({t:z[1][t]for t in ("pair","observed","predicted")} if z[1]["status"]=="cycle obstruction"else None),"alternate_simple_spectrum_polynomial_ascending":alternate,"verified_tensor_coefficients":count})
 print(json.dumps(out,default=str,indent=2))
if __name__=="__main__":main()
