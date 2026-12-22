#!/usr/bin/env python3
"""Find coprime integral tangent minors for generic 4x3x3 geometric border rank ≤5."""
import random,itertools,math,json
rng=random.Random(106303)
dim=(4,3,3);coords=list(itertools.product(*[range(n)for n in dim]))
def jac(X):
    C=[]
    for a in X:
      assert all(any(v)for v in a)
      for k in range(3):
        for j in range(dim[k]):
          C.append([int(z[k]==j)*math.prod(a[h][z[h]] for h in range(3) if h!=k)for z in coords])
    return list(map(list,zip(*C)))
def piv(A,p):
    A=[[(x%p) for x in z]for z in A];P=[];r=0
    for j in range(len(A[0])):
      s=next((k for k in range(r,len(A))if A[k][j]),None)
      if s is None:continue
      A[r],A[s]=A[s],A[r]
      u=pow(A[r][j],-1,p)
      for k in range(r+1,len(A)):
        x=A[k][j]*u%p
        if x:A[k]=[(b-x*c)%p for b,c in zip(A[k],A[r])]
      r+=1;P.append(j)
      if r==len(A):return P
    return P
def det(A):
    A=[z.copy()for z in A];last=1;sign=1;n=len(A)
    for i in range(n-1):
      j=next((j for j in range(i,n)if A[j][i]),None)
      if j is None:return 0
      if j!=i:A[i],A[j]=A[j],A[i];sign=-sign
      c=A[i][i]
      for j in range(i+1,n):
        for k in range(i+1,n):
          x=A[j][k]*c-A[j][i]*A[i][k]
          assert x%last==0
          A[j][k]=x//last
        A[j][i]=0
      last=c
    return sign*A[-1][-1]
def prime_factor(n):
    k=2
    while k*k<=n:
      if n%k==0:return k
      k+=1
    return n
def gen():
  V=[]
  for _ in range(5):
    u=[]
    for n in dim:
      a=[rng.choice([-1,0,1]) for _ in range(n)]
      if not any(a): a[0]=1
      u.append(a)
    V.append(u)
  return V
def main():
  G=0; proof=[];t=0
  while G!=1 and t<1500:
    t+=1
    p=2 if G==0 else prime_factor(G)
    X=gen();A=jac(X);J=piv(A,p)
    if len(J)!=36:continue
    D=det([[r[j]for j in J]for r in A]);g=math.gcd(G,abs(D))
    if g!=G:
      G=g
      proof.append({'p':p,'terms':X,'minor_columns':J,'determinant':D,'gcd':G})
  assert G==1
  print(json.dumps({'tries':t,'complementary_tangent_minors':proof},indent=2))
if __name__=="__main__":main()
